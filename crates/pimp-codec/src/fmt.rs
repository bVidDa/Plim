//! Canonical human-readable formatters for [`Expr`], [`Func`], [`BridgedExpr`], and [`BridgedFunc`].

use crate::eid::{Expr, NodeKind};
use crate::fid::Func;
use crate::peid::{BridgedExpr, BridgedFunc};

/// Format an [`Expr`] in canonical lambda notation (`λv0. ...`).
#[must_use]
pub fn format_expr(expr: &Expr, context: u64) -> String {
    fn go(expr: &Expr, idx: usize, d: u64) -> (String, usize) {
        let node = &expr.nodes[idx];
        let d_in = d + node.k;
        let mut out = String::new();
        for i in 0..node.k {
            out.push_str(&format!("λv{}. ", d + i));
        }
        match &node.kind {
            NodeKind::Var(v) => {
                out.push_str(&format!("v{v}"));
                (out, idx + 1)
            }
            NodeKind::Nat(c) => {
                out.push_str(&c.to_string());
                (out, idx + 1)
            }
            NodeKind::App { right } => {
                let (mut ls, r_idx) = go(expr, idx + 1, d_in);
                debug_assert_eq!(r_idx, *right);
                let (mut rs, nxt) = go(expr, r_idx, d_in);
                if expr.nodes[idx + 1].k > 0 {
                    ls = format!("({ls})");
                }
                if expr.nodes[r_idx].k > 0
                    || matches!(expr.nodes[r_idx].kind, NodeKind::App { .. })
                {
                    rs = format!("({rs})");
                }
                out.push_str(&format!("{ls} {rs}"));
                (out, nxt)
            }
        }
    }

    if expr.nodes.is_empty() {
        return String::new();
    }
    go(expr, 0, context).0
}

/// Format a [`Func`] in canonical `.xd`-style block notation using lambda syntax.
#[must_use]
pub fn format_func(func: &Func, context: u64) -> String {
    let params: Vec<String> = (0..func.arity)
        .map(|i| format!("v{}", context + i))
        .collect();
    let mut lines = vec![format!("function({}) {{", params.join(", "))];
    let base = context + func.arity;
    for (i, assign) in func.assigns.iter().enumerate() {
        let d = base + i as u64;
        lines.push(format!("    v{d} = {}", format_expr(assign, d)));
    }
    let ret_d = base + func.assigns.len() as u64;
    let rets: Vec<String> = func
        .returns
        .iter()
        .map(|r| format_expr(r, ret_d))
        .collect();
    lines.push(format!("    return {}", rets.join(", ")));
    lines.push("}".to_string());
    lines.join("\n")
}

fn js_var_name(level: u64, context: u64, arity: u64, assigns_visible: u64) -> String {
    if level < context {
        return format!("P{level}");
    }
    let rel_param = level - context;
    if rel_param < arity {
        return format!("x{rel_param}");
    }
    let rel_assign = rel_param - arity;
    if rel_assign < assigns_visible {
        return format!("a{rel_assign}");
    }
    format!("v{}", rel_assign - assigns_visible)
}

fn format_expr_js_scoped(
    expr: &Expr,
    context: u64,
    arity: u64,
    assigns_visible: u64,
) -> String {
    fn go(
        expr: &Expr,
        idx: usize,
        d: u64,
        context: u64,
        arity: u64,
        assigns_visible: u64,
    ) -> (String, usize) {
        let node = &expr.nodes[idx];
        let d_in = d + node.k;
        let mut out = String::new();
        if node.k > 0 {
            let binders: Vec<String> = (0..node.k)
                .map(|i| js_var_name(d + i, context, arity, assigns_visible))
                .collect();
            out.push_str(&format!("({}) => ", binders.join(", ")));
        }
        match &node.kind {
            NodeKind::Var(v) => {
                out.push_str(&js_var_name(*v, context, arity, assigns_visible));
                (out, idx + 1)
            }
            NodeKind::Nat(c) => {
                out.push_str(&c.to_string());
                (out, idx + 1)
            }
            NodeKind::App { right } => {
                let mut arg_indices = vec![*right];
                let mut head_idx = idx + 1;
                while expr.nodes[head_idx].k == 0 {
                    if let NodeKind::App { right: inner_right } = expr.nodes[head_idx].kind {
                        arg_indices.push(inner_right);
                        head_idx += 1;
                    } else {
                        break;
                    }
                }
                arg_indices.reverse();
                let (mut head_s, mut cur) =
                    go(expr, head_idx, d_in, context, arity, assigns_visible);
                if expr.nodes[head_idx].k > 0 {
                    head_s = format!("({head_s})");
                }
                let mut arg_strs = Vec::with_capacity(arg_indices.len());
                for expected_idx in arg_indices {
                    debug_assert_eq!(cur, expected_idx);
                    let (arg_s, nxt) = go(expr, cur, d_in, context, arity, assigns_visible);
                    arg_strs.push(arg_s);
                    cur = nxt;
                }
                out.push_str(&format!("{head_s}({})", arg_strs.join(", ")));
                (out, cur)
            }
        }
    }

    if expr.nodes.is_empty() {
        return String::new();
    }
    let init_depth = context + arity + assigns_visible;
    go(expr, 0, init_depth, context, arity, assigns_visible).0
}

/// Format an [`Expr`] in clean JS/`.xd`-style syntax (`f(a, b)`, `(v0) => ...`, PIDs `P0..`).
#[must_use]
pub fn format_expr_js(expr: &Expr, context: u64) -> String {
    format_expr_js_scoped(expr, context, 0, 0)
}

/// Format a [`Func`] in clean JS/`.xd`-style syntax with disjoint namespaces:
/// external PIDs `P0..`, params `x0..`, local assigns `a0..`, and inner lambda binders `v0..`.
#[must_use]
pub fn format_func_js(func: &Func, context: u64) -> String {
    let params: Vec<String> = (0..func.arity).map(|i| format!("x{i}")).collect();
    let mut lines = vec![format!("function({}) {{", params.join(", "))];
    for (i, assign) in func.assigns.iter().enumerate() {
        let rhs = format_expr_js_scoped(assign, context, func.arity, i as u64);
        lines.push(format!("    a{i} = {rhs}"));
    }
    let total_assigns = func.assigns.len() as u64;
    let rets: Vec<String> = func
        .returns
        .iter()
        .map(|r| format_expr_js_scoped(r, context, func.arity, total_assigns))
        .collect();
    lines.push(format!("    return {}", rets.join(", ")));
    lines.push("}".to_string());
    lines.join("\n")
}

/// Format a [`BridgedExpr`] with its `PID` table header (when non-empty) and JS-style expression.
#[must_use]
pub fn format_bridged_expr(be: &BridgedExpr) -> String {
    let body = format_expr_js(&be.expr, be.pids.len() as u64);
    if be.pids.is_empty() {
        return body;
    }
    let header: Vec<String> = be
        .pids
        .iter()
        .enumerate()
        .map(|(i, pid)| format!("P{i}=PID({pid})"))
        .collect();
    format!("[{}] {body}", header.join(", "))
}

/// Format a [`BridgedFunc`] with its `PID` table header (when non-empty) and JS-style function.
#[must_use]
pub fn format_bridged_func(bf: &BridgedFunc) -> String {
    let body = format_func_js(&bf.func, bf.pids.len() as u64);
    if bf.pids.is_empty() {
        return body;
    }
    let header: Vec<String> = bf
        .pids
        .iter()
        .enumerate()
        .map(|(i, pid)| format!("P{i}=PID({pid})"))
        .collect();
    format!("[{}]\n{body}", header.join(", "))
}
