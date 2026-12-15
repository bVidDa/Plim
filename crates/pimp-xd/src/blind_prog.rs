//! Blind `.xd` TIPL `program $name(...) { ... }` parser and canonical compiler.

use std::collections::HashMap;
use std::sync::Arc;

use blind_codec::{encode, Limits, Node, Row};
use blind_ir::{lower_tree, RegionIr};
use num_bigint::BigUint;

use crate::ast::XdError;

/// A compiled Blind TIPL program parsed from a `program $name(...) { ... }` block.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompiledBlindProgram {
    pub name: String,
    pub pid: BigUint,
    pub width: usize,
    pub params: Vec<usize>,
    pub constants: Vec<(usize, BigUint)>,
    pub outputs: Vec<usize>,
    pub ir: Arc<RegionIr>,
}

#[inline]
const fn is_name_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'$' || b == b'_'
}

#[inline]
fn is_name(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(is_name_byte)
}

#[inline]
fn is_program_name(s: &str) -> bool {
    s.len() >= 2 && s.as_bytes()[0] == b'$' && s.bytes().all(is_name_byte)
}

#[inline]
fn is_decimal(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit())
}

#[derive(Clone, Copy, Debug)]
struct Token<'a> {
    text: &'a str,
    line: usize,
}

struct Tokens<'a> {
    tokens: Vec<Token<'a>>,
    pos: usize,
}

impl<'a> Tokens<'a> {
    fn new(source: &'a str, start_line: usize) -> Self {
        Self { tokens: scan_tokens(source, start_line), pos: 0 }
    }

    #[inline]
    fn peek(&self) -> Token<'a> {
        self.tokens[self.pos]
    }

    #[inline]
    fn take(&mut self) -> Token<'a> {
        let tok = self.tokens[self.pos];
        if self.pos + 1 < self.tokens.len() {
            self.pos += 1;
        }
        tok
    }

    #[inline]
    fn accept(&mut self, expected: &str) -> Option<Token<'a>> {
        let tok = self.tokens[self.pos];
        if tok.text == expected {
            if self.pos + 1 < self.tokens.len() {
                self.pos += 1;
            }
            Some(tok)
        } else {
            None
        }
    }

    fn expect(&mut self, expected: &str) -> Result<Token<'a>, XdError> {
        if let Some(tok) = self.accept(expected) {
            return Ok(tok);
        }
        let tok = self.peek();
        let msg = if expected.is_empty() {
            "expected end of input".to_string()
        } else {
            format!("expected '{expected}'")
        };
        Err(XdError::new(tok.line, msg))
    }
}

fn scan_tokens(source: &str, start_line: usize) -> Vec<Token<'_>> {
    let bytes = source.as_bytes();
    let mut tokens = Vec::new();
    let mut i = 0usize;
    let mut line = start_line;
    while i < bytes.len() {
        match bytes[i] {
            b'\r' => {
                i += if i + 1 < bytes.len() && bytes[i + 1] == b'\n' { 2 } else { 1 };
                line += 1;
            }
            b'\n' => {
                i += 1;
                line += 1;
            }
            b'#' => {
                i += 1;
                while i < bytes.len() && bytes[i] != b'\n' && bytes[i] != b'\r' {
                    i += 1;
                }
            }
            b' ' | b'\t' | 0x0b | 0x0c => i += 1,
            b if is_name_byte(b) => {
                let start = i;
                i += 1;
                while i < bytes.len() && is_name_byte(bytes[i]) {
                    i += 1;
                }
                tokens.push(Token { text: &source[start..i], line });
            }
            b if b.is_ascii() => {
                tokens.push(Token { text: &source[i..i + 1], line });
                i += 1;
            }
            _ => {
                let ch = source[i..].chars().next().expect("valid UTF-8 char");
                let end = i + ch.len_utf8();
                if !ch.is_whitespace() {
                    tokens.push(Token { text: &source[i..end], line });
                }
                i = end;
            }
        }
    }
    tokens.push(Token { text: "", line });
    tokens
}

fn parse_name_list<'a>(tokens: &mut Tokens<'a>, end: &str) -> Result<Vec<Token<'a>>, XdError> {
    if tokens.accept(end).is_some() {
        return Ok(Vec::new());
    }
    let mut result = Vec::new();
    loop {
        let tok = tokens.take();
        if !is_name(tok.text) {
            return Err(XdError::new(tok.line, "expected a variable name"));
        }
        result.push(tok);
        if tokens.accept(",").is_none() {
            tokens.expect(end)?;
            return Ok(result);
        }
    }
}

fn register_unique<'a>(
    list: &[Token<'a>],
    known: &mut HashMap<&'a str, usize>,
    msg: &str,
) -> Result<(), XdError> {
    for &tok in list {
        if let Some(&earlier) = known.get(tok.text) {
            return Err(XdError::new(tok.line, format!("{msg} '{}' (first at line {earlier})", tok.text)));
        }
        known.insert(tok.text, tok.line);
    }
    Ok(())
}

fn read_row<'a>(
    tokens: &mut Tokens<'a>,
    names: &mut HashMap<&'a str, u32>,
    blocked: &HashMap<&'a str, usize>,
    is_call: bool,
) -> Result<(Row, Vec<Token<'a>>), XdError> {
    let limits = if is_call { [1usize; 3] } else { [2usize; 3] };
    let mut roles: [Vec<u32>; 3] = [Vec::new(), Vec::new(), Vec::new()];
    let mut seen: HashMap<&'a str, usize> = HashMap::new();
    let mut controls: Vec<Token<'a>> = Vec::new();

    for (role, &maximum) in limits.iter().enumerate() {
        if role == 0 || is_name(tokens.peek().text) {
            loop {
                let tok = tokens.take();
                if !is_name(tok.text) {
                    return Err(XdError::new(tok.line, "expected a variable name"));
                }
                if roles[role].len() == maximum {
                    return Err(XdError::new(tok.line, "too many variables in this role"));
                }
                if let Some(&prev) = seen.get(tok.text) {
                    return Err(XdError::new(
                        tok.line,
                        format!("duplicate variable '{}' in instruction (first at line {prev})", tok.text),
                    ));
                }
                if let Some(&anc) = blocked.get(tok.text) {
                    return Err(XdError::new(
                        tok.line,
                        format!("ancestor control '{}' is inaccessible (declared at line {anc})", tok.text),
                    ));
                }
                seen.insert(tok.text, tok.line);
                if is_call && role != 1 {
                    controls.push(tok);
                }
                let next_id = u32::try_from(names.len())
                    .map_err(|_| XdError::new(tok.line, "too many variables in program"))?;
                let id = *names.entry(tok.text).or_insert(next_id);
                roles[role].push(id);
                if tokens.accept(",").is_none() {
                    break;
                }
            }
        }
        if role == 2 || tokens.accept("|").is_none() {
            break;
        }
    }

    let [sources, guards, targets] = roles;
    Ok((Row::new(sources, guards, targets), controls))
}

fn read_tree<'a>(
    tokens: &mut Tokens<'a>,
    end: &str,
) -> Result<(Vec<Node>, HashMap<&'a str, u32>), XdError> {
    let mut names: HashMap<&'a str, u32> = HashMap::new();
    let mut blocked: HashMap<&'a str, usize> = HashMap::new();
    let mut stack: Vec<(Option<Row>, Vec<Node>, Vec<&'a str>)> = vec![(None, Vec::new(), Vec::new())];

    loop {
        let is_call_frame = stack.last().expect("root frame").0.is_some();
        let closer = if is_call_frame { "]" } else { end };
        let tok = tokens.peek();

        if tok.text == closer {
            if stack.last().expect("frame").1.is_empty() {
                return Err(XdError::new(tok.line, "each tree and child body must be nonempty"));
            }
            if !is_call_frame {
                return Ok((stack.pop().expect("root frame").1, names));
            }
            tokens.take();
            let (header, body, controls) = stack.pop().expect("call frame");
            for name in controls {
                blocked.remove(name);
            }
            let call = Node::Call { header: header.expect("call header"), body };
            stack.last_mut().expect("parent frame").1.push(call);
        } else if tokens.accept("(").is_some() {
            let (row, _) = read_row(tokens, &mut names, &blocked, false)?;
            tokens.expect(")")?;
            stack.last_mut().expect("frame").1.push(Node::Ordinary(row));
        } else if tokens.accept("[").is_some() {
            let (header, controls) = read_row(tokens, &mut names, &blocked, true)?;
            let mut control_names = Vec::with_capacity(controls.len());
            for ctl in controls {
                blocked.insert(ctl.text, ctl.line);
                control_names.push(ctl.text);
            }
            stack.push((Some(header), Vec::new(), control_names));
        } else {
            let msg = if closer.is_empty() {
                "expected an instruction".to_string()
            } else {
                format!("expected an instruction or '{closer}'")
            };
            return Err(XdError::new(tok.line, msg));
        }
    }
}

/// Parse one complete Blind `.xd` `program $name(...) { ... }` block into a canonical
/// [`CompiledBlindProgram`].
pub fn parse_blind_program(source: &str, start_line: usize) -> Result<CompiledBlindProgram, XdError> {
    let mut tokens = Tokens::new(source, start_line);
    let prog_tok = tokens.expect("program")?;
    let name_tok = tokens.take();
    if !is_program_name(name_tok.text) {
        return Err(XdError::new(name_tok.line, "expected a program name starting with '$'"));
    }

    tokens.expect("(")?;
    let param_toks = parse_name_list(&mut tokens, ")")?;
    let mut initialized: HashMap<&str, usize> = HashMap::new();
    register_unique(&param_toks, &mut initialized, "duplicate parameter")?;
    tokens.expect("{")?;

    let mut output_toks: Option<Vec<Token<'_>>> = None;
    let mut const_toks: Vec<(Token<'_>, BigUint)> = Vec::new();
    while is_decimal(tokens.peek().text) {
        let key = tokens.take();
        let value = key
            .text
            .parse::<BigUint>()
            .map_err(|_| XdError::new(key.line, "expected a nonnegative decimal integer"))?;
        tokens.expect("=")?;
        tokens.expect("[")?;
        let group = parse_name_list(&mut tokens, "]")?;
        if value.bits() == 0 {
            if output_toks.is_some() || !const_toks.is_empty() {
                return Err(XdError::new(key.line, "outputs may be declared once, before positive constants"));
            }
            output_toks = Some(group);
        } else {
            if group.is_empty() {
                return Err(XdError::new(key.line, "a positive constant needs at least one variable"));
            }
            register_unique(&group, &mut initialized, "variable already has an initial value")?;
            for var in group {
                const_toks.push((var, value.clone()));
            }
        }
    }

    let (nodes, names) = read_tree(&mut tokens, "}")?;
    tokens.expect("}")?;
    tokens.expect("")?;

    let (pid_nat, order) = encode(&nodes, &Limits::default())
        .map_err(|e| XdError::new(prog_tok.line, format!("Blind codec error: {e}")))?;
    let width = order.len();
    let mut label_to_canon = vec![0usize; width];
    for (canon_idx, &orig) in order.iter().enumerate() {
        label_to_canon[orig as usize] = canon_idx;
    }

    let resolve = |tok: Token<'_>| -> Result<usize, XdError> {
        let orig = names.get(tok.text).copied().ok_or_else(|| {
            XdError::new(tok.line, format!("variable '{}' does not appear in the tree", tok.text))
        })?;
        Ok(label_to_canon[orig as usize])
    };

    let params = param_toks.into_iter().map(resolve).collect::<Result<Vec<_>, _>>()?;
    let mut constants = Vec::with_capacity(const_toks.len());
    for (tok, val) in const_toks {
        constants.push((resolve(tok)?, val));
    }
    constants.sort_by_key(|(idx, _)| *idx);
    let outputs = match output_toks {
        Some(group) => group.into_iter().map(resolve).collect::<Result<Vec<_>, _>>()?,
        None => Vec::new(),
    };

    let ir = lower_tree(&nodes)
        .map_err(|e| XdError::new(prog_tok.line, format!("Blind IR lowering error: {e}")))?;
    debug_assert_eq!(ir.width, width);

    Ok(CompiledBlindProgram {
        name: name_tok.text.to_string(),
        pid: pid_nat.to_biguint(),
        width,
        params,
        constants,
        outputs,
        ir,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use blind_bigint::Nat;
    use blind_codec::decode;

    fn assert_pid_roundtrip(prog: &CompiledBlindProgram) {
        assert!(prog.pid > BigUint::from(0u32));
        let decoded = decode(&Nat::from_biguint(prog.pid.clone()), &Limits::default(), None).unwrap();
        let (re_pid, order) = encode(&decoded, &Limits::default()).unwrap();
        assert_eq!(re_pid.to_biguint(), prog.pid);
        assert_eq!(order.len(), prog.width);
        let decoded_ir = lower_tree(&decoded).unwrap();
        assert_eq!(decoded_ir.ir_hash, prog.ir.ir_hash);
        assert_eq!(decoded_ir.width, prog.width);
    }

    #[test]
    fn parses_arithmetic_library_and_pow_with_pid_roundtrip() {
        let dup = parse_blind_program("# dup\nprogram $dup(x) {\n    0=[a,b]\n    (x||a,b)\n}\n", 1).unwrap();
        assert_eq!((dup.name.as_str(), dup.width, &dup.params, &dup.outputs), ("$dup", 3, &vec![0], &vec![1, 2]));
        assert!(dup.constants.is_empty());
        assert_pid_roundtrip(&dup);

        let add = parse_blind_program("program $add(x,y) {\n    0=[r]\n    (x||r)\n    (y||r)\n}", 8).unwrap();
        assert_eq!((add.name.as_str(), add.width, &add.params, &add.outputs), ("$add", 3, &vec![0, 2], &vec![1]));
        assert!(add.constants.is_empty());
        assert_pid_roundtrip(&add);

        let sub = parse_blind_program("program $sub(x,y) {\n    0=[r]\n    (x,y)\n    (x||r)\n}", 14).unwrap();
        assert_eq!((sub.name.as_str(), sub.width, &sub.params, &sub.outputs), ("$sub", 3, &vec![0, 1], &vec![2]));
        assert!(sub.constants.is_empty());
        assert_pid_roundtrip(&sub);

        let mul = parse_blind_program("program $mul(x,y) {\n    0=[r]\n    [x (y||r,t) (t||y)]\n}", 20).unwrap();
        assert_eq!((mul.name.as_str(), mul.width, &mul.params, &mul.outputs), ("$mul", 4, &vec![0, 1], &vec![2]));
        assert!(mul.constants.is_empty());
        assert_pid_roundtrip(&mul);

        let divmod = parse_blind_program(
            "# Exact floor division\nprogram $divmod(n, d) {\n    0=[q, rem]\n    1=[one, go]\n    (n||rem, t)\n    [t|go\n        (rem, d||u)\n        (one||ok, one_bak)\n        (one_bak||one)\n        (ok|d|trash)\n        (u|d|rem, d_add)\n        (u||d)\n        (d_add||d)\n        (go||trash)\n        (ok||go, q)\n    ]\n}",
            25,
        ).unwrap();
        assert_eq!((divmod.name.as_str(), divmod.width), ("$divmod", 12));
        assert_eq!(divmod.params, vec![0, 4]);
        assert_eq!(divmod.constants, vec![(3, BigUint::from(1u32)), (6, BigUint::from(1u32))]);
        assert_eq!(divmod.outputs, vec![11, 1]);
        assert_pid_roundtrip(&divmod);

        let pow = parse_blind_program(
            "program $pow(base, exp) {\n    0=[res]\n    1=[res]\n    [exp\n        [res (base||next, b_bak) (b_bak||base)]\n        (next||res)\n    ]\n}",
            1,
        ).unwrap();
        assert_eq!((pow.name.as_str(), pow.width, pow.ir.depth), ("$pow", 5, 2));
        assert_eq!(pow.params, vec![2, 0]);
        assert_eq!(pow.constants, vec![(1, BigUint::from(1u32))]);
        assert_eq!(pow.outputs, vec![1]);
        assert_pid_roundtrip(&pow);
    }

    #[test]
    fn allows_digit_leading_vars_and_ancestor_guard() {
        let prog = parse_blind_program(
            "program $guard_ok(0, 1a) {\n    0=[2_out]\n    [0|1a|c (1a||2_out)]\n}",
            1,
        ).unwrap();
        assert_eq!((prog.width, &prog.params, &prog.outputs), (4, &vec![0, 1], &vec![3]));
        assert_pid_roundtrip(&prog);
    }

    #[test]
    fn rejects_invalid_programs() {
        assert!(parse_blind_program("program $bad(t) { [t (t||r)] }", 1).unwrap_err().message.contains("ancestor control"));
        assert!(parse_blind_program("program $bad(t) { [t||c (c||r)] }", 1).unwrap_err().message.contains("ancestor control"));
        assert!(parse_blind_program("program $bad(x) { (x||x) }", 1).unwrap_err().message.contains("duplicate variable"));
        assert!(parse_blind_program("program $bad(x) { (x,x) }", 1).unwrap_err().message.contains("duplicate variable"));
        let out_err = parse_blind_program("program $bad(x) {\n    1=[c]\n    0=[r]\n    (x||c,r)\n}", 10).unwrap_err();
        assert_eq!(out_err.line, 12);
        assert!(out_err.message.contains("before positive constants"));
        assert!(parse_blind_program("program $bad(x) { 1=[x] (x||r) }", 1).unwrap_err().message.contains("already has an initial value"));
        assert!(parse_blind_program("program $bad(x, y) { (x||r) }", 1).unwrap_err().message.contains("does not appear in the tree"));
        assert!(parse_blind_program("program $bad(x) { }", 1).unwrap_err().message.contains("nonempty"));
        assert!(parse_blind_program("program $bad(x) { [x] }", 1).unwrap_err().message.contains("nonempty"));
        assert!(parse_blind_program("program $bad(t) { [t [u (t||r)]] }", 1).unwrap_err().message.contains("ancestor control"));
        assert!(parse_blind_program("program $bad(x) { 1=[] (x||r) }", 1).unwrap_err().message.contains("at least one variable"));
        assert!(parse_blind_program("program $bad(x) { 0=[x] 0=[r] (x||r) }", 1).unwrap_err().message.contains("before positive constants"));
    }
}
