//! Lexer and recursive-descent parser for Pimp `.xd` scripts.

use crate::ast::{FuncDef, Script, Stmt, SurfaceExpr, XdError};
use num_bigint::BigUint;

#[derive(Clone, Debug, PartialEq, Eq)]
enum TokKind {
    KwFunction,
    KwReturn,
    KwEval,
    Ident(String),
    Global(String),
    Nat(BigUint),
    LParen,
    RParen,
    LBrace,
    RBrace,
    Comma,
    Eq,
    Arrow,
    Dot,
    Newline,
    Eof,
}

#[derive(Clone, Debug)]
struct Token {
    kind: TokKind,
    line: usize,
}

fn lex(src: &str) -> Result<Vec<Token>, XdError> {
    let bytes = src.as_bytes();
    let mut i = 0usize;
    let mut line = 1usize;
    let mut out = Vec::new();

    while i < bytes.len() {
        let b = bytes[i];
        match b {
            b' ' | b'\t' | b'\r' => i += 1,
            b'\n' => {
                out.push(Token {
                    kind: TokKind::Newline,
                    line,
                });
                line += 1;
                i += 1;
            }
            b'#' => {
                while i < bytes.len() && bytes[i] != b'\n' {
                    i += 1;
                }
            }
            b'(' => {
                out.push(Token {
                    kind: TokKind::LParen,
                    line,
                });
                i += 1;
            }
            b')' => {
                out.push(Token {
                    kind: TokKind::RParen,
                    line,
                });
                i += 1;
            }
            b'{' => {
                out.push(Token {
                    kind: TokKind::LBrace,
                    line,
                });
                i += 1;
            }
            b'}' => {
                out.push(Token {
                    kind: TokKind::RBrace,
                    line,
                });
                i += 1;
            }
            b',' => {
                out.push(Token {
                    kind: TokKind::Comma,
                    line,
                });
                i += 1;
            }
            b'.' => {
                out.push(Token {
                    kind: TokKind::Dot,
                    line,
                });
                i += 1;
            }
            b'=' => {
                if i + 1 < bytes.len() && bytes[i + 1] == b'>' {
                    out.push(Token {
                        kind: TokKind::Arrow,
                        line,
                    });
                    i += 2;
                } else {
                    out.push(Token {
                        kind: TokKind::Eq,
                        line,
                    });
                    i += 1;
                }
            }
            b'$' => {
                let start = i;
                i += 1;
                while i < bytes.len()
                    && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_')
                {
                    i += 1;
                }
                if i == start + 1 {
                    return Err(XdError::new(line, "expected identifier after '$'"));
                }
                out.push(Token {
                    kind: TokKind::Global(src[start..i].to_string()),
                    line,
                });
            }
            b'0'..=b'9' => {
                let start = i;
                while i < bytes.len() && bytes[i].is_ascii_digit() {
                    i += 1;
                }
                let val: BigUint = src[start..i]
                    .parse()
                    .map_err(|_| XdError::new(line, "invalid natural literal"))?;
                out.push(Token {
                    kind: TokKind::Nat(val),
                    line,
                });
            }
            b'A'..=b'Z' | b'a'..=b'z' | b'_' => {
                let start = i;
                while i < bytes.len()
                    && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_')
                {
                    i += 1;
                }
                let word = &src[start..i];
                let kind = match word {
                    "function" => TokKind::KwFunction,
                    "return" => TokKind::KwReturn,
                    "eval" => TokKind::KwEval,
                    _ => TokKind::Ident(word.to_string()),
                };
                out.push(Token { kind, line });
            }
            _ => {
                return Err(XdError::new(
                    line,
                    format!("unexpected character '{}'", b as char),
                ));
            }
        }
    }
    out.push(Token {
        kind: TokKind::Eof,
        line,
    });
    Ok(out)
}

struct Parser {
    tokens: Vec<Token>,
    pos: usize,
}

impl Parser {
    fn peek(&self) -> &Token {
        &self.tokens[self.pos]
    }

    fn peek_at(&self, offset: usize) -> Option<&Token> {
        self.tokens.get(self.pos + offset)
    }

    fn bump(&mut self) -> Token {
        let tok = self.tokens[self.pos].clone();
        if self.pos + 1 < self.tokens.len() {
            self.pos += 1;
        }
        tok
    }

    fn skip_newlines(&mut self) {
        while matches!(self.peek().kind, TokKind::Newline) {
            self.bump();
        }
    }

    fn expect(&mut self, expected: TokKind, msg: &str) -> Result<Token, XdError> {
        if self.peek().kind == expected {
            Ok(self.bump())
        } else {
            Err(XdError::new(self.peek().line, msg))
        }
    }

    fn parse_script(&mut self) -> Result<Script, XdError> {
        let mut stmts = Vec::new();
        loop {
            self.skip_newlines();
            match &self.peek().kind {
                TokKind::Eof => break,
                TokKind::KwFunction => stmts.push(Stmt::Func(self.parse_func_def()?)),
                TokKind::KwEval => {
                    self.bump();
                    let expr = self.parse_expr()?;
                    stmts.push(Stmt::Eval(expr));
                }
                TokKind::Global(_) => {
                    let tok = self.bump();
                    let TokKind::Global(name) = tok.kind else {
                        unreachable!()
                    };
                    self.expect(TokKind::Eq, "expected '=' after global name")?;
                    let expr = self.parse_expr()?;
                    stmts.push(Stmt::Global { name, expr });
                }
                _ => {
                    return Err(XdError::new(
                        self.peek().line,
                        "expected 'function', '$name =', or 'eval'",
                    ));
                }
            }
        }
        Ok(Script { stmts })
    }

    fn parse_param_list(&mut self) -> Result<Vec<String>, XdError> {
        self.expect(TokKind::LParen, "expected '('")?;
        let mut params = Vec::new();
        if self.peek().kind != TokKind::RParen {
            loop {
                match self.bump() {
                    Token {
                        kind: TokKind::Ident(name),
                        ..
                    } => params.push(name),
                    other => {
                        return Err(XdError::new(other.line, "expected parameter identifier"));
                    }
                }
                if self.peek().kind == TokKind::Comma {
                    self.bump();
                } else {
                    break;
                }
            }
        }
        self.expect(TokKind::RParen, "expected ')'")?;
        Ok(params)
    }

    fn parse_func_def(&mut self) -> Result<FuncDef, XdError> {
        self.expect(TokKind::KwFunction, "expected 'function'")?;
        let name = match self.bump() {
            Token {
                kind: TokKind::Global(n),
                ..
            } => n,
            other => {
                return Err(XdError::new(
                    other.line,
                    "function name must start with '$'",
                ));
            }
        };
        let params = self.parse_param_list()?;

        if self.peek().kind == TokKind::Eq {
            self.bump();
            let expr = self.parse_expr()?;
            return Ok(FuncDef {
                name,
                params,
                assigns: Vec::new(),
                returns: vec![expr],
            });
        }

        self.skip_newlines();
        self.expect(TokKind::LBrace, "expected '{' or '=' in function definition")?;
        let mut assigns = Vec::new();
        let returns = loop {
            self.skip_newlines();
            match &self.peek().kind {
                TokKind::KwReturn => {
                    self.bump();
                    let mut rets = vec![self.parse_expr()?];
                    while self.peek().kind == TokKind::Comma {
                        self.bump();
                        rets.push(self.parse_expr()?);
                    }
                    self.skip_newlines();
                    self.expect(TokKind::RBrace, "expected '}' after return statement")?;
                    break rets;
                }
                TokKind::Ident(_) => {
                    let tok = self.bump();
                    let TokKind::Ident(lhs) = tok.kind else {
                        unreachable!()
                    };
                    self.expect(TokKind::Eq, "expected '=' in assignment")?;
                    let rhs = self.parse_expr()?;
                    assigns.push((lhs, rhs));
                }
                _ => {
                    return Err(XdError::new(
                        self.peek().line,
                        "expected assignment or 'return' inside function block",
                    ));
                }
            }
        };

        Ok(FuncDef {
            name,
            params,
            assigns,
            returns,
        })
    }

    fn is_lambda_start(&self) -> bool {
        if self.peek().kind != TokKind::LParen {
            return false;
        }
        let mut offset = 1usize;
        if let Some(tok) = self.peek_at(offset) {
            if tok.kind == TokKind::RParen {
                return matches!(
                    self.peek_at(offset + 1).map(|t| &t.kind),
                    Some(TokKind::Arrow)
                );
            }
        }
        loop {
            match self.peek_at(offset).map(|t| &t.kind) {
                Some(TokKind::Ident(_)) => offset += 1,
                _ => return false,
            }
            match self.peek_at(offset).map(|t| &t.kind) {
                Some(TokKind::Comma) => offset += 1,
                Some(TokKind::RParen) => {
                    return matches!(
                        self.peek_at(offset + 1).map(|t| &t.kind),
                        Some(TokKind::Arrow)
                    );
                }
                _ => return false,
            }
        }
    }

    fn parse_expr(&mut self) -> Result<SurfaceExpr, XdError> {
        if self.is_lambda_start() {
            let params = self.parse_param_list()?;
            if params.is_empty() {
                return Err(XdError::new(
                    self.peek().line,
                    "lambda must have at least one parameter",
                ));
            }
            self.expect(TokKind::Arrow, "expected '=>'")?;
            let body = self.parse_expr()?;
            return Ok(SurfaceExpr::Lam {
                params,
                body: Box::new(body),
            });
        }
        self.parse_app()
    }

    fn parse_app(&mut self) -> Result<SurfaceExpr, XdError> {
        let mut expr = self.parse_postfix()?;
        while matches!(
            &self.peek().kind,
            TokKind::Nat(_) | TokKind::Ident(_) | TokKind::Global(_) | TokKind::LParen
        ) {
            if self.is_lambda_start() {
                let arg = self.parse_expr()?;
                expr = SurfaceExpr::App {
                    func: Box::new(expr),
                    arg: Box::new(arg),
                };
                break;
            }
            let arg = self.parse_postfix()?;
            expr = SurfaceExpr::App {
                func: Box::new(expr),
                arg: Box::new(arg),
            };
        }
        Ok(expr)
    }

    fn parse_postfix(&mut self) -> Result<SurfaceExpr, XdError> {
        let mut expr = self.parse_atom()?;
        loop {
            match &self.peek().kind {
                TokKind::LParen if !self.is_lambda_start() => {
                    self.bump();
                    if self.peek().kind == TokKind::RParen {
                        self.bump();
                        continue;
                    }
                    loop {
                        let arg = self.parse_expr()?;
                        expr = SurfaceExpr::App {
                            func: Box::new(expr),
                            arg: Box::new(arg),
                        };
                        if self.peek().kind == TokKind::Comma {
                            self.bump();
                        } else {
                            break;
                        }
                    }
                    self.expect(TokKind::RParen, "expected ')' after arguments")?;
                }
                TokKind::Dot => {
                    self.bump();
                    let tok = self.bump();
                    let TokKind::Nat(idx_big) = tok.kind else {
                        return Err(XdError::new(
                            tok.line,
                            "expected non-negative output index after '.'",
                        ));
                    };
                    let idx: usize = idx_big
                        .try_into()
                        .map_err(|_| XdError::new(tok.line, "projection index overflow"))?;
                    expr = SurfaceExpr::Project {
                        target: Box::new(expr),
                        index: idx,
                    };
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
            TokKind::LParen => {
                let inner = self.parse_expr()?;
                self.expect(TokKind::RParen, "expected ')'")?;
                Ok(inner)
            }
            _ => Err(XdError::new(tok.line, "expected expression")),
        }
    }
}

/// Parse a `.xd` source string into a [`Script`].
pub fn parse_script(src: &str) -> Result<Script, XdError> {
    let tokens = lex(src)?;
    let mut parser = Parser { tokens, pos: 0 };
    parser.parse_script()
}
