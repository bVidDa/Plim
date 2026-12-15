//! Lexer and recursive-descent parser for unified Pimp + Blind `.xd` scripts.
//!
//! Enforces strict JS-like call syntax (`f(a, b)`, `f()`, `f(a)(b)` — zero whitespace
//! juxtaposition) and uses a modal balanced-brace scanner for top-level Blind `program` blocks.

use crate::ast::{AssignStmt, FuncDef, LoopClause, LoopExpr, Script, Stmt, SurfaceExpr, XdError};
use num_bigint::BigUint;

#[derive(Clone, Debug, PartialEq, Eq)]
enum TokKind {
    KwFunction, KwReturn, KwEval, KwImport, KwLoop, KwFor, KwWhile,
    ProgramRaw { name: String, source: String },
    Ident(String), Global(String), Nat(BigUint), StrLit(String),
    LParen, RParen, LBrace, RBrace, Comma, Semicolon, Eq, Arrow, Dot, Newline, Eof,
}

#[derive(Clone, Debug)]
struct Token { kind: TokKind, line: usize }

impl Token { fn new(kind: TokKind, line: usize) -> Self { Self { kind, line } } }

fn skip_ws_and_comments(bytes: &[u8], i: &mut usize, line: &mut usize) {
    while *i < bytes.len() {
        match bytes[*i] {
            b' ' | b'\t' | b'\r' => *i += 1,
            b'\n' => { *line += 1; *i += 1; }
            b'#' => while *i < bytes.len() && bytes[*i] != b'\n' { *i += 1; },
            _ => break,
        }
    }
}

fn scan_balanced(
    bytes: &[u8], i: &mut usize, line: &mut usize,
    open: u8, close: u8, start_line: usize, err: &str,
) -> Result<(), XdError> {
    if *i >= bytes.len() || bytes[*i] != open { return Err(XdError::new(*line, err)); }
    let mut depth = 1usize;
    *i += 1;
    while *i < bytes.len() && depth > 0 {
        match bytes[*i] {
            b'#' => while *i < bytes.len() && bytes[*i] != b'\n' { *i += 1; },
            b'\n' => { *line += 1; *i += 1; }
            b if b == open => { depth += 1; *i += 1; }
            b if b == close => { depth -= 1; *i += 1; }
            _ => *i += 1,
        }
    }
    if depth != 0 { Err(XdError::new(start_line, err)) } else { Ok(()) }
}

/// Modal scanner for a balanced top-level `program $name(...) { ... }` block.
fn scan_program_raw(src: &str, start: usize, start_line: usize) -> Result<(String, String, usize, usize), XdError> {
    let bytes = src.as_bytes();
    let (mut i, mut line) = (start + "program".len(), start_line);
    skip_ws_and_comments(bytes, &mut i, &mut line);
    if i >= bytes.len() || bytes[i] != b'$' { return Err(XdError::new(line, "expected program name starting with '$'")); }
    let name_start = i;
    i += 1;
    while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_' || bytes[i] == b'$') { i += 1; }
    if i == name_start + 1 { return Err(XdError::new(line, "expected program name starting with '$'")); }
    let name = src[name_start..i].to_string();
    skip_ws_and_comments(bytes, &mut i, &mut line);
    scan_balanced(bytes, &mut i, &mut line, b'(', b')', start_line, "unterminated '(...)' in program header")?;
    skip_ws_and_comments(bytes, &mut i, &mut line);
    scan_balanced(bytes, &mut i, &mut line, b'{', b'}', start_line, "unterminated '{...}' in program block")?;
    Ok((name, src[start..i].to_string(), i, line))
}

fn is_followed_by_arrow(bytes: &[u8], mut i: usize) -> bool {
    while i < bytes.len() && matches!(bytes[i], b' ' | b'\t') { i += 1; }
    i + 1 < bytes.len() && bytes[i] == b'=' && bytes[i + 1] == b'>'
}

fn lex(src: &str) -> Result<Vec<Token>, XdError> {
    let bytes = src.as_bytes();
    let (mut i, mut line, mut braces, mut parens) = (0usize, 1usize, 0usize, 0usize);
    let mut at_stmt_start = true;
    let mut out = Vec::new();

    while i < bytes.len() {
        let b = bytes[i];
        match b {
            b' ' | b'\t' | b'\r' => i += 1,
            b'\n' => { out.push(Token::new(TokKind::Newline, line)); line += 1; i += 1; if braces == 0 && parens == 0 { at_stmt_start = true; } }
            b'#' => while i < bytes.len() && bytes[i] != b'\n' { i += 1; },
            b'(' => { out.push(Token::new(TokKind::LParen, line)); parens += 1; at_stmt_start = false; i += 1; }
            b')' => { out.push(Token::new(TokKind::RParen, line)); parens = parens.saturating_sub(1); at_stmt_start = false; i += 1; }
            b'{' => { out.push(Token::new(TokKind::LBrace, line)); braces += 1; at_stmt_start = false; i += 1; }
            b'}' => { out.push(Token::new(TokKind::RBrace, line)); braces = braces.saturating_sub(1); if braces == 0 && parens == 0 { at_stmt_start = true; } i += 1; }
            b';' => { out.push(Token::new(TokKind::Semicolon, line)); if braces == 0 && parens == 0 { at_stmt_start = true; } i += 1; }
            b',' => { out.push(Token::new(TokKind::Comma, line)); at_stmt_start = false; i += 1; }
            b'.' => { out.push(Token::new(TokKind::Dot, line)); at_stmt_start = false; i += 1; }
            b'=' => {
                if i + 1 < bytes.len() && bytes[i + 1] == b'>' { out.push(Token::new(TokKind::Arrow, line)); i += 2; }
                else { out.push(Token::new(TokKind::Eq, line)); i += 1; }
                at_stmt_start = false;
            }
            b'"' => {
                let start = i; i += 1;
                while i < bytes.len() && !matches!(bytes[i], b'"' | b'\n' | b'\r') { i += 1; }
                if i >= bytes.len() || bytes[i] != b'"' { return Err(XdError::new(line, "unterminated string literal")); }
                out.push(Token::new(TokKind::StrLit(src[start + 1..i].to_string()), line)); i += 1; at_stmt_start = false;
            }
            b'$' => {
                let start = i; i += 1;
                while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') { i += 1; }
                if i == start + 1 { return Err(XdError::new(line, "expected identifier after '$'")); }
                out.push(Token::new(TokKind::Global(src[start..i].to_string()), line)); at_stmt_start = false;
            }
            b'0'..=b'9' => {
                let start = i;
                while i < bytes.len() && bytes[i].is_ascii_digit() { i += 1; }
                let val: BigUint = src[start..i].parse().map_err(|_| XdError::new(line, "invalid natural literal"))?;
                out.push(Token::new(TokKind::Nat(val), line)); at_stmt_start = false;
            }
            b'A'..=b'Z' | b'a'..=b'z' | b'_' => {
                let start = i;
                while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') { i += 1; }
                let word = &src[start..i];
                if word == "program" && braces == 0 && parens == 0 && at_stmt_start && !is_followed_by_arrow(bytes, i) {
                    let (name, source, next_i, next_line) = scan_program_raw(src, start, line)?;
                    out.push(Token::new(TokKind::ProgramRaw { name, source }, line));
                    (i, line, at_stmt_start) = (next_i, next_line, true);
                    continue;
                }
                let kind = match word {
                    "function" => TokKind::KwFunction, "return" => TokKind::KwReturn, "eval" => TokKind::KwEval,
                    "import" => TokKind::KwImport, "loop" => TokKind::KwLoop, "for" => TokKind::KwFor, "while" => TokKind::KwWhile,
                    _ => TokKind::Ident(word.to_string()),
                };
                out.push(Token::new(kind, line)); at_stmt_start = false;
            }
            _ => return Err(XdError::new(line, format!("unexpected character '{}'", b as char))),
        }
    }
    out.push(Token::new(TokKind::Eof, line));
    Ok(out)
}

struct Parser { tokens: Vec<Token>, pos: usize }

impl Parser {
    fn peek(&self) -> &Token { &self.tokens[self.pos] }
    fn peek_kind_at(&self, offset: usize) -> Option<&TokKind> { self.tokens.get(self.pos + offset).map(|t| &t.kind) }
    fn bump(&mut self) -> Token {
        let tok = self.tokens[self.pos].clone();
        if self.pos + 1 < self.tokens.len() { self.pos += 1; }
        tok
    }
    fn skip_newlines(&mut self) { while matches!(self.peek().kind, TokKind::Newline) { self.bump(); } }
    fn skip_separators(&mut self) { while matches!(self.peek().kind, TokKind::Newline | TokKind::Semicolon) { self.bump(); } }
    fn expect(&mut self, expected: TokKind, msg: &str) -> Result<Token, XdError> {
        if self.peek().kind == expected { Ok(self.bump()) } else { Err(XdError::new(self.peek().line, msg)) }
    }
    fn expect_stmt_end(&self, allow_rbrace: bool, msg: &str) -> Result<(), XdError> {
        let ok = matches!(self.peek().kind, TokKind::Newline | TokKind::Semicolon)
            || (!allow_rbrace && self.peek().kind == TokKind::Eof)
            || (allow_rbrace && self.peek().kind == TokKind::RBrace);
        if ok { Ok(()) } else { Err(XdError::new(self.peek().line, msg)) }
    }

    fn parse_script(&mut self) -> Result<Script, XdError> {
        let mut stmts = Vec::new();
        loop {
            self.skip_separators();
            match &self.peek().kind {
                TokKind::Eof => break,
                TokKind::KwImport => {
                    let kw = self.bump();
                    let TokKind::StrLit(path) = self.bump().kind else { return Err(XdError::new(kw.line, "expected quoted path after 'import'")); };
                    self.expect_stmt_end(false, "unexpected tokens after import statement")?;
                    stmts.push(Stmt::Import { path, line: kw.line });
                }
                TokKind::ProgramRaw { .. } => {
                    let Token { kind: TokKind::ProgramRaw { name, source }, line } = self.bump() else { unreachable!() };
                    stmts.push(Stmt::ProgramRaw { name, source, line });
                }
                TokKind::KwFunction => stmts.push(Stmt::Func(self.parse_func_def()?)),
                TokKind::KwEval => {
                    let line = self.bump().line;
                    let expr = self.parse_expr()?;
                    self.expect_stmt_end(false, "unexpected token after eval (use f(a, b))")?;
                    stmts.push(Stmt::Eval { expr, line });
                }
                TokKind::Global(_) if matches!(self.peek_kind_at(1), Some(TokKind::Eq)) => {
                    let Token { kind: TokKind::Global(name), line } = self.bump() else { unreachable!() };
                    self.bump();
                    let expr = self.parse_expr()?;
                    self.expect_stmt_end(false, "unexpected token after global (use f(a, b))")?;
                    stmts.push(Stmt::Global { name, expr, line });
                }
                TokKind::Ident(_) if matches!(self.peek_kind_at(1), Some(TokKind::Eq)) => {
                    return Err(XdError::new(self.peek().line, "top-level global name must start with '$'"));
                }
                _ => {
                    let line = self.peek().line;
                    let expr = self.parse_expr()?;
                    self.expect_stmt_end(false, "unexpected token after expression (whitespace juxtaposition forbidden)")?;
                    stmts.push(Stmt::Eval { expr, line });
                }
            }
        }
        Ok(Script { stmts })
    }

    fn parse_paren_list<T>(&mut self, mut item: impl FnMut(&mut Self) -> Result<T, XdError>) -> Result<Vec<T>, XdError> {
        self.expect(TokKind::LParen, "expected '('")?;
        self.skip_newlines();
        let mut out = Vec::new();
        while self.peek().kind != TokKind::RParen {
            out.push(item(self)?);
            self.skip_newlines();
            if self.peek().kind == TokKind::Comma { self.bump(); self.skip_newlines(); } else { break; }
        }
        self.expect(TokKind::RParen, "expected ')'")?;
        Ok(out)
    }

    fn parse_param_list(&mut self) -> Result<Vec<String>, XdError> {
        self.parse_paren_list(|p| match p.bump() {
            Token { kind: TokKind::Ident(name), .. } => Ok(name),
            tok => Err(XdError::new(tok.line, "expected parameter identifier")),
        })
    }

    fn parse_expr_list(&mut self) -> Result<Vec<SurfaceExpr>, XdError> {
        self.parse_paren_list(Self::parse_expr)
    }

    fn parse_paren_expr(&mut self, msg: &str) -> Result<SurfaceExpr, XdError> {
        self.expect(TokKind::LParen, msg)?;
        self.skip_newlines();
        let expr = self.parse_expr()?;
        self.skip_newlines();
        self.expect(TokKind::RParen, "expected ')'")?;
        Ok(expr)
    }

    fn parse_block_body(&mut self, open_err: &str) -> Result<(Vec<AssignStmt>, Vec<SurfaceExpr>), XdError> {
        self.skip_newlines();
        self.expect(TokKind::LBrace, open_err)?;
        let mut assigns = Vec::new();
        let returns = loop {
            self.skip_separators();
            match &self.peek().kind {
                TokKind::KwReturn => {
                    self.bump();
                    let mut rets = vec![self.parse_expr()?];
                    while self.peek().kind == TokKind::Comma { self.bump(); self.skip_newlines(); rets.push(self.parse_expr()?); }
                    self.expect_stmt_end(true, "unexpected token after return (use f(a, b))")?;
                    self.skip_separators();
                    self.expect(TokKind::RBrace, "expected '}' after return statement")?;
                    break rets;
                }
                TokKind::Ident(_) => {
                    let first = self.bump();
                    let TokKind::Ident(first_name) = first.kind else { unreachable!() };
                    let mut lhs = vec![first_name];
                    while self.peek().kind == TokKind::Comma {
                        self.bump();
                        let next = self.bump();
                        let TokKind::Ident(v) = next.kind else { return Err(XdError::new(next.line, "expected variable after ','")); };
                        lhs.push(v);
                    }
                    self.expect(TokKind::Eq, "expected '=' in assignment")?;
                    let rhs = self.parse_expr()?;
                    self.expect_stmt_end(true, "unexpected token after assignment (use f(a, b))")?;
                    assigns.push(AssignStmt { lhs, rhs, line: first.line });
                }
                _ => return Err(XdError::new(self.peek().line, "expected assignment or 'return' inside block")),
            }
        };
        Ok((assigns, returns))
    }

    fn parse_func_def(&mut self) -> Result<FuncDef, XdError> {
        self.expect(TokKind::KwFunction, "expected 'function'")?;
        let tok = self.bump();
        let TokKind::Global(name) = tok.kind else {
            return Err(XdError::new(tok.line, "function name must start with '$'"));
        };
        let params = self.parse_param_list()?;
        if self.peek().kind == TokKind::Eq {
            self.bump();
            let expr = self.parse_expr()?;
            self.expect_stmt_end(false, "unexpected token after function body (use f(a, b))")?;
            return Ok(FuncDef { name, params, assigns: Vec::new(), returns: vec![expr] });
        }
        let (assigns, returns) = self.parse_block_body("expected '{' or '=' in function definition")?;
        Ok(FuncDef { name, params, assigns, returns })
    }

    fn parse_loop_expr(&mut self, line: usize) -> Result<SurfaceExpr, XdError> {
        let inits = self.parse_expr_list()?;
        if inits.is_empty() { return Err(XdError::new(line, "loop requires at least one initial value")); }
        self.skip_newlines();
        let clause = match self.peek().kind {
            TokKind::KwFor => {
                self.bump();
                let count = Box::new(self.parse_paren_expr("expected '(' after 'for'")?);
                self.skip_newlines();
                if self.peek().kind == TokKind::KwWhile {
                    self.bump();
                    let cond = Box::new(self.parse_paren_expr("expected '(' after 'while'")?);
                    LoopClause::ForWhile { count, cond }
                } else { LoopClause::For(count) }
            }
            TokKind::KwWhile => {
                self.bump();
                LoopClause::While(Box::new(self.parse_paren_expr("expected '(' after 'while'")?))
            }
            _ => return Err(XdError::new(self.peek().line, "expected 'for' or 'while' clause in loop")),
        };
        let (assigns, returns) = self.parse_block_body("expected '{' in loop body")?;
        if inits.len() != returns.len() {
            return Err(XdError::new(line, format!("loop arity mismatch: {} init(s) vs {} return(s)", inits.len(), returns.len())));
        }
        Ok(SurfaceExpr::Loop(Box::new(LoopExpr { inits, clause, assigns, returns, line })))
    }

    fn is_paren_lambda_start(&self) -> bool {
        if self.peek().kind != TokKind::LParen { return false; }
        let mut off = 1usize;
        while matches!(self.peek_kind_at(off), Some(TokKind::Newline)) { off += 1; }
        if matches!(self.peek_kind_at(off), Some(TokKind::RParen)) {
            return matches!(self.peek_kind_at(off + 1), Some(TokKind::Arrow));
        }
        loop {
            if !matches!(self.peek_kind_at(off), Some(TokKind::Ident(_))) { return false; }
            off += 1;
            while matches!(self.peek_kind_at(off), Some(TokKind::Newline)) { off += 1; }
            match self.peek_kind_at(off) {
                Some(TokKind::Comma) => {
                    off += 1;
                    while matches!(self.peek_kind_at(off), Some(TokKind::Newline)) { off += 1; }
                    if matches!(self.peek_kind_at(off), Some(TokKind::RParen)) {
                        return matches!(self.peek_kind_at(off + 1), Some(TokKind::Arrow));
                    }
                }
                Some(TokKind::RParen) => return matches!(self.peek_kind_at(off + 1), Some(TokKind::Arrow)),
                _ => return false,
            }
        }
    }

    fn parse_expr(&mut self) -> Result<SurfaceExpr, XdError> {
        if self.is_paren_lambda_start() {
            let params = self.parse_param_list()?;
            if params.is_empty() {
                return Err(XdError::new(self.peek().line, "lambda needs at least one parameter"));
            }
            self.expect(TokKind::Arrow, "expected '=>'")?;
            return Ok(SurfaceExpr::Lam { params, body: Box::new(self.parse_expr()?) });
        }
        if matches!(self.peek().kind, TokKind::Ident(_)) && matches!(self.peek_kind_at(1), Some(TokKind::Arrow)) {
            let TokKind::Ident(param) = self.bump().kind else { unreachable!() };
            self.bump();
            return Ok(SurfaceExpr::Lam { params: vec![param], body: Box::new(self.parse_expr()?) });
        }
        self.parse_postfix()
    }

    fn parse_postfix(&mut self) -> Result<SurfaceExpr, XdError> {
        let mut expr = self.parse_atom()?;
        loop {
            match &self.peek().kind {
                TokKind::LParen => {
                    let args = self.parse_expr_list()?;
                    expr = SurfaceExpr::Call { callee: Box::new(expr), args };
                }
                TokKind::Dot => {
                    self.bump();
                    let tok = self.bump();
                    let TokKind::Nat(idx_big) = tok.kind else {
                        return Err(XdError::new(tok.line, "expected output index after '.'"));
                    };
                    let index: usize = idx_big.try_into().map_err(|_| XdError::new(tok.line, "projection index overflow"))?;
                    expr = SurfaceExpr::Project { target: Box::new(expr), index };
                }
                _ => break,
            }
        }
        Ok(expr)
    }

    fn parse_atom(&mut self) -> Result<SurfaceExpr, XdError> {
        let tok = self.bump();
        match tok.kind {
            TokKind::Nat(n) => Ok(SurfaceExpr::Nat(n)),
            TokKind::Ident(s) => Ok(SurfaceExpr::Local(s)),
            TokKind::Global(s) => Ok(SurfaceExpr::Global(s)),
            TokKind::KwLoop => self.parse_loop_expr(tok.line),
            TokKind::LParen => {
                self.skip_newlines();
                let inner = self.parse_expr()?;
                self.skip_newlines();
                self.expect(TokKind::RParen, "expected ')'")?;
                Ok(inner)
            }
            _ => Err(XdError::new(tok.line, "expected expression")),
        }
    }
}

/// Parse a `.xd` source string into a [`Script`].
pub fn parse_script(src: &str) -> Result<Script, XdError> {
    let src = src.strip_prefix('\u{feff}').unwrap_or(src);
    let tokens = lex(src)?;
    let mut parser = Parser { tokens, pos: 0 };
    parser.parse_script()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rejects_whitespace_juxtaposition() {
        for bad in [
            "eval f a", "f a", "function $g(f, a) = f a",
            "function $g(f, a) { r = f a\n return r }",
            "function $g(f, a) { return f a }", "eval $add(f a, 1)", "$x = $id 5",
        ] {
            assert!(parse_script(bad).is_err(), "must reject juxtaposition: {bad:?}");
        }
    }

    #[test]
    fn parses_js_calls_lambdas_multiline_and_projections() {
        let src = "import \"lib/math.xd\";\n$k = x => f(x);\neval f(a, b)\neval f()\neval f(a)(b)\n$divmod(\n 43,\n 5,\n).1\n";
        let s = parse_script(src).unwrap();
        assert_eq!(s.stmts.len(), 6);
        assert_eq!(s.stmts[0], Stmt::Import { path: "lib/math.xd".into(), line: 1 });
        assert!(matches!(&s.stmts[1], Stmt::Global { name, expr: SurfaceExpr::Lam { params, .. }, .. } if name == "$k" && params == &["x"]));
        assert!(matches!(&s.stmts[2], Stmt::Eval { expr: SurfaceExpr::Call { args, .. }, .. } if args.len() == 2));
        assert!(matches!(&s.stmts[3], Stmt::Eval { expr: SurfaceExpr::Call { args, .. }, .. } if args.is_empty()));
        assert!(matches!(&s.stmts[4], Stmt::Eval { expr: SurfaceExpr::Call { callee, args }, .. } if args.len() == 1 && matches!(callee.as_ref(), SurfaceExpr::Call { .. })));
        assert!(matches!(&s.stmts[5], Stmt::Eval { expr: SurfaceExpr::Project { index: 1, .. }, .. }));
    }

    #[test]
    fn parses_multi_output_destructuring_and_unified_program() {
        let src = "program $add(x, y) {\n 0=[r]\n # comment with }\n (x||r)\n (y||r)\n}\nfunction $f(x, y) {\n a, b = $divmod(x, y);\n return $add(a, 1), b\n}\n";
        let s = parse_script(src).unwrap();
        assert_eq!(s.stmts.len(), 2);
        match &s.stmts[0] {
            Stmt::ProgramRaw { name, source, line } => {
                assert_eq!((name.as_str(), *line), ("$add", 1));
                assert!(source.starts_with("program $add(x, y) {") && source.ends_with('}'));
                assert!(source.contains("0=[r]") && source.contains("(x||r)"));
            }
            other => panic!("expected ProgramRaw, got {other:?}"),
        }
        match &s.stmts[1] {
            Stmt::Func(f) => {
                assert_eq!(f.name, "$f");
                assert_eq!(f.assigns[0].lhs, vec!["a", "b"]);
                assert_eq!(f.returns.len(), 2);
            }
            other => panic!("expected Func, got {other:?}"),
        }
    }

    #[test]
    fn parses_loop_clauses_and_rejects_arity_mismatch() {
        let src = "function $f(n, x, y) {\n a, b = loop(0, 1) for (n) { return b, $add(a, b); }\n c, d = loop(x, y) while (d) { q, r = $divmod(c, d)\n return d, r }\n e, f = loop(x, y) for (100) while (e) { return f, e }\n return a, c, e\n}\neval loop(0) for (5) { return x }\n";
        let s = parse_script(src).unwrap();
        assert_eq!(s.stmts.len(), 2);
        let Stmt::Func(f) = &s.stmts[0] else { panic!("expected Func"); };
        assert_eq!(f.assigns.len(), 3);
        assert!(matches!(&f.assigns[0].rhs, SurfaceExpr::Loop(l) if matches!(l.clause, LoopClause::For(_)) && l.inits.len() == 2 && l.returns.len() == 2));
        assert!(matches!(&f.assigns[1].rhs, SurfaceExpr::Loop(l) if matches!(l.clause, LoopClause::While(_)) && l.assigns.len() == 1));
        assert!(matches!(&f.assigns[2].rhs, SurfaceExpr::Loop(l) if matches!(l.clause, LoopClause::ForWhile { .. }) && l.inits.len() == 2));
        assert!(matches!(&s.stmts[1], Stmt::Eval { expr: SurfaceExpr::Loop(l), .. } if l.inits.len() == 1));
        for bad in [
            "function $b(n) { a, b = loop(0, 1) for (n) { return a }\n return a }",
            "function $b(n) { a = loop(0) while (a) { return a, 1 }\n return a }",
            "eval loop() for (5) { return 0 }",
            "eval loop(0) { return 0 }",
            "eval loop(0) for (5) { x = 1 }",
        ] {
            assert!(parse_script(bad).is_err(), "must reject invalid loop: {bad:?}");
        }
    }
}
