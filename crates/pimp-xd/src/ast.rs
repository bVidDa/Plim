//! Surface AST for unified Pimp + Blind `.xd` scripts.

use num_bigint::BigUint;

/// A parsed `.xd` expression with explicit JS-style call syntax.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SurfaceExpr {
    Nat(BigUint),
    Local(String),
    Global(String),
    Lam {
        params: Vec<String>,
        body: Box<SurfaceExpr>,
    },
    /// Explicit call `callee(arg0, arg1, ...)` (zero whitespace juxtaposition).
    Call {
        callee: Box<SurfaceExpr>,
        args: Vec<SurfaceExpr>,
    },
    /// Output projection `expr.index` (e.g., `$divmod(43, 5).1` for multi-output calls).
    Project {
        target: Box<SurfaceExpr>,
        index: usize,
    },
    /// First-class pure functional `loop(...) for/while { ... return ... }` expression.
    Loop(Box<LoopExpr>),
}

/// Iteration / termination clause for a [`LoopExpr`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LoopClause {
    For(Box<SurfaceExpr>),
    While(Box<SurfaceExpr>),
    ForWhile {
        count: Box<SurfaceExpr>,
        cond: Box<SurfaceExpr>,
    },
}

/// Pure functional loop expression lowering to exact `peid-v1`/`pfid-v1` terms.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoopExpr {
    pub inits: Vec<SurfaceExpr>,
    pub clause: LoopClause,
    pub assigns: Vec<AssignStmt>,
    pub returns: Vec<SurfaceExpr>,
    pub line: usize,
}

/// A sequential local binding inside a `function` block.
///
/// Supports both single binding (`a = expr`, `lhs.len() == 1`) and
/// multi-output destructuring (`q, r = $divmod(a, b)`, `lhs.len() >= 2`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AssignStmt {
    pub lhs: Vec<String>,
    pub rhs: SurfaceExpr,
    pub line: usize,
}

/// A top-level function definition in `.xd`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FuncDef {
    pub name: String,
    pub params: Vec<String>,
    pub assigns: Vec<AssignStmt>,
    pub returns: Vec<SurfaceExpr>,
}

/// A top-level statement in a unified `.xd` script.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Stmt {
    /// Sandboxed relative import: `import "relative/path.xd"`.
    Import { path: String, line: usize },
    /// Raw balanced Blind `program $name(...) { ... }` block handed to `blind_prog`.
    ProgramRaw {
        name: String,
        source: String,
        line: usize,
    },
    /// Pure functional Pimp `function $name(...) { ... }` or `= expr`.
    Func(FuncDef),
    /// Top-level global binding `$name = expr`.
    Global {
        name: String,
        expr: SurfaceExpr,
        line: usize,
    },
    /// Evaluation statement (`eval expr` or bare top-level expression).
    Eval { expr: SurfaceExpr, line: usize },
}

/// A parsed `.xd` script.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Script {
    pub stmts: Vec<Stmt>,
}

/// Error returned during lexing, parsing, importing, compilation, or execution.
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
