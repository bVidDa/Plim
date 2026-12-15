//! Surface AST for Pimp `.xd` functional scripts.

use num_bigint::BigUint;

/// A parsed `.xd` expression.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SurfaceExpr {
    Nat(BigUint),
    Local(String),
    Global(String),
    Lam {
        params: Vec<String>,
        body: Box<SurfaceExpr>,
    },
    App {
        func: Box<SurfaceExpr>,
        arg: Box<SurfaceExpr>,
    },
    /// Output projection `expr.index` (e.g., `$demo(3, 4).1` for multi-output functions).
    Project {
        target: Box<SurfaceExpr>,
        index: usize,
    },
}

/// A top-level function definition in `.xd`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FuncDef {
    pub name: String,
    pub params: Vec<String>,
    pub assigns: Vec<(String, SurfaceExpr)>,
    pub returns: Vec<SurfaceExpr>,
}

/// A top-level statement in a `.xd` script.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Stmt {
    Func(FuncDef),
    Global { name: String, expr: SurfaceExpr },
    Eval(SurfaceExpr),
}

/// A parsed `.xd` script.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Script {
    pub stmts: Vec<Stmt>,
}

/// Error returned during lexing, parsing, compilation, or execution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct XdError {
    pub line: usize,
    pub message: String,
}

impl XdError {
    #[must_use]
    pub fn new(line: usize, message: impl Into<String>) -> Self {
        Self {
            line,
            message: message.into(),
        }
    }
}

impl core::fmt::Display for XdError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "line {}: {}", self.line, self.message)
    }
}

impl std::error::Error for XdError {}
