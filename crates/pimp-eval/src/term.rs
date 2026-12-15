//! De Bruijn-indexed lambda + native Church `Nat` AST and conversions to/from `pimp_codec::Expr`.

use num_bigint::BigUint;
use pimp_codec::{Expr, Node, NodeKind};

/// Internal evaluation term with 0-based De Bruijn indices and native exact `Nat`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Term {
    /// 0-based De Bruijn index (`0` = innermost binder).
    Var(u32),
    /// Lambda abstraction.
    Lam(Box<Term>),
    /// Binary application.
    App(Box<Term>, Box<Term>),
    /// Native arbitrary-precision natural literal with exact pure-beta Church semantics.
    Nat(BigUint),
    /// Internal Church readout sentinel representing `λx. Succ^k(x)`.
    AddK(BigUint),
    /// Internal Church readout sentinel representing `Succ^v(0)`.
    Acc(BigUint),
}

impl Term {
    /// Identity combinator `λx. x` (`I`).
    #[must_use]
    pub fn identity() -> Self {
        Self::Lam(Box::new(Self::Var(0)))
    }

    /// Convert a compressed preorder [`Expr`] (De Bruijn levels) into a [`Term`] (De Bruijn indices).
    #[must_use]
    pub fn from_expr(expr: &Expr, context: u64) -> Self {
        fn go(expr: &Expr, idx: usize, d: u64) -> (Term, usize) {
            let node = &expr.nodes[idx];
            let d_in = d + node.k;
            let (mut term, nxt) = match &node.kind {
                NodeKind::Var(v) => {
                    let db_idx = (d_in - 1 - *v) as u32;
                    (Term::Var(db_idx), idx + 1)
                }
                NodeKind::Nat(c) => (Term::Nat(c.clone()), idx + 1),
                NodeKind::App { .. } => {
                    let (lt, r_idx) = go(expr, idx + 1, d_in);
                    let (rt, nxt) = go(expr, r_idx, d_in);
                    (Term::App(Box::new(lt), Box::new(rt)), nxt)
                }
            };
            for _ in 0..node.k {
                term = Term::Lam(Box::new(term));
            }
            (term, nxt)
        }
        go(expr, 0, context).0
    }

    /// Convert a closed/context-valid [`Term`] back into a canonical preorder [`Expr`].
    /// Returns `None` if the term contains readout sentinels (`AddK`/`Acc`) or out-of-range free vars.
    #[must_use]
    pub fn to_expr(&self, context: u64) -> Option<Expr> {
        fn go(mut term: &Term, d: u64, out: &mut Vec<Node>) -> Option<()> {
            let mut k = 0u64;
            while let Term::Lam(body) = term {
                k = k.checked_add(1)?;
                term = body;
            }
            let d_in = d.checked_add(k)?;
            match term {
                Term::Var(idx) => {
                    let idx64 = u64::from(*idx);
                    if idx64 >= d_in {
                        return None;
                    }
                    out.push(Node {
                        k,
                        kind: NodeKind::Var(d_in - 1 - idx64),
                    });
                    Some(())
                }
                Term::Nat(c) => {
                    out.push(Node {
                        k,
                        kind: NodeKind::Nat(c.clone()),
                    });
                    Some(())
                }
                Term::App(l, r) => {
                    let app_pos = out.len();
                    out.push(Node {
                        k,
                        kind: NodeKind::App { right: 0 },
                    });
                    go(l, d_in, out)?;
                    let right_pos = out.len();
                    if let NodeKind::App { right } = &mut out[app_pos].kind {
                        *right = right_pos;
                    }
                    go(r, d_in, out)?;
                    Some(())
                }
                Term::AddK(_) | Term::Acc(_) => None,
                Term::Lam(_) => unreachable!(),
            }
        }
        let mut nodes = Vec::new();
        go(self, context, &mut nodes)?;
        Some(Expr { nodes })
    }

    /// Shift free De Bruijn indices `>= cutoff` by `delta` (signed).
    #[must_use]
    pub fn shift(&self, delta: i32, cutoff: u32) -> Self {
        if delta == 0 {
            return self.clone();
        }
        match self {
            Self::Nat(c) => Self::Nat(c.clone()),
            Self::AddK(k) => Self::AddK(k.clone()),
            Self::Acc(v) => Self::Acc(v.clone()),
            Self::Var(i) => {
                if *i >= cutoff {
                    Self::Var((*i as i64 + i64::from(delta)) as u32)
                } else {
                    Self::Var(*i)
                }
            }
            Self::Lam(body) => Self::Lam(Box::new(body.shift(delta, cutoff + 1))),
            Self::App(l, r) => Self::App(
                Box::new(l.shift(delta, cutoff)),
                Box::new(r.shift(delta, cutoff)),
            ),
        }
    }

    /// Capture-avoiding De Bruijn substitution `self[idx := val]`, decrementing indices `> idx`.
    #[must_use]
    pub fn subst(&self, idx: u32, val: &Term) -> Self {
        match self {
            Self::Nat(c) => Self::Nat(c.clone()),
            Self::AddK(k) => Self::AddK(k.clone()),
            Self::Acc(v) => Self::Acc(v.clone()),
            Self::Var(i) => {
                if *i == idx {
                    val.clone()
                } else if *i > idx {
                    Self::Var(*i - 1)
                } else {
                    Self::Var(*i)
                }
            }
            Self::Lam(body) => Self::Lam(Box::new(body.subst(idx + 1, &val.shift(1, 0)))),
            Self::App(l, r) => Self::App(Box::new(l.subst(idx, val)), Box::new(r.subst(idx, val))),
        }
    }

    /// Count total AST nodes iteratively (stack-safe for arbitrary depth).
    #[must_use]
    pub fn size(&self) -> usize {
        let mut count = 0usize;
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            count += 1;
            match node {
                Self::Lam(b) => stack.push(b),
                Self::App(l, r) => {
                    stack.push(r);
                    stack.push(l);
                }
                Self::Var(_) | Self::Nat(_) | Self::AddK(_) | Self::Acc(_) => {}
            }
        }
        count
    }

    /// Compute maximum AST nesting depth iteratively (stack-safe).
    #[must_use]
    pub fn depth(&self) -> usize {
        let mut max_d = 0usize;
        let mut stack = vec![(self, 1usize)];
        while let Some((node, d)) = stack.pop() {
            if d > max_d {
                max_d = d;
            }
            match node {
                Self::Lam(b) => stack.push((b, d + 1)),
                Self::App(l, r) => {
                    stack.push((r, d + 1));
                    stack.push((l, d + 1));
                }
                Self::Var(_) | Self::Nat(_) | Self::AddK(_) | Self::Acc(_) => {}
            }
        }
        max_d
    }
}
