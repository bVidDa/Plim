"""Independent literal reference oracle for Pimp (eid-v1, fid-v1, peid-v1, pfid-v1, pure-beta + Church Nat).

Zero floating-point arithmetic. Mirrors docs/FORMAT.md and docs/SEMANTICS.md literally.
"""

from __future__ import annotations

from dataclasses import dataclass

GAMMA = 8


def gamma_decode(n: int) -> tuple[int, int]:
    """Bijection N -> N x N via prefix-free Elias-gamma."""
    if n < 0:
        raise ValueError("n must be >= 0")
    p = n + 1
    z = (p & -p).bit_length() - 1
    t = (p >> (z + 1)) & ((1 << z) - 1)
    val = ((1 << z) - 1) + t
    rem = p >> (2 * z + 1)
    return val, rem


def gamma_encode(val: int, rem: int) -> int:
    """Exact inverse of gamma_decode."""
    if val < 0 or rem < 0:
        raise ValueError("val and rem must be >= 0")
    block = val + 1
    z = block.bit_length() - 1
    t = block - (1 << z)
    p = (1 << z) | (t << (z + 1)) | (rem << (2 * z + 1))
    return p - 1


@dataclass(frozen=True)
class ExprNode:
    """Preorder compressed node: k leading lambdas + ('var'|'app'|'nat', value)."""

    k: int
    kind: str  # "var", "app", "nat"
    val: int   # var level, right-child index (for app), or nat constant


@dataclass(frozen=True)
class Func:
    """Pimp function: arity k, sequential assigns, and >= 1 return expressions."""

    arity: int
    assigns: tuple[tuple[ExprNode, ...], ...]
    returns: tuple[tuple[ExprNode, ...], ...]


@dataclass(frozen=True)
class BridgedExpr:
    """Pimp bridged expression (`peid-v1`): strictly increasing Blind PIDs >= 1 + Expr."""

    pids: tuple[int, ...]
    expr: tuple[ExprNode, ...]


@dataclass(frozen=True)
class BridgedFunc:
    """Pimp bridged function (`pfid-v1`): strictly increasing Blind PIDs >= 1 + Func."""

    pids: tuple[int, ...]
    func: Func


def _decode_head(n: int, depth: int, more: bool) -> tuple[ExprNode, int]:
    d = depth
    for k in range(GAMMA):
        if more:
            q, r = divmod(n, d + 3)
            if r < d:
                return ExprNode(k, "var", r), q
            if r == d:
                d += 1
                n = q
                continue
            if r == d + 1:
                return ExprNode(k, "app", 0), q
            c, h = gamma_decode(q)
            return ExprNode(k, "nat", c), h
        else:
            if n < d:
                return ExprNode(k, "var", n), 0
            q, r = divmod(n - d, 3)
            if r == 0:
                d += 1
                n = q
                continue
            if r == 1:
                return ExprNode(k, "app", 0), q
            return ExprNode(k, "nat", q), 0

    extra, h = gamma_decode(n)
    k_total = GAMMA + extra
    D = d + extra
    if more:
        q, r = divmod(h, D + 2)
        if r < D:
            return ExprNode(k_total, "var", r), q
        if r == D:
            return ExprNode(k_total, "app", 0), q
        c, h2 = gamma_decode(q)
        return ExprNode(k_total, "nat", c), h2
    else:
        if h < D:
            return ExprNode(k_total, "var", h), 0
        q, r = divmod(h - D, 2)
        if r == 0:
            return ExprNode(k_total, "app", 0), q
        return ExprNode(k_total, "nat", q), 0


def _decode_one_expr(n: int, init_depth: int, outer_more: bool) -> tuple[tuple[ExprNode, ...], int]:
    nodes: list[ExprNode] = []
    pending: list[tuple[int, int]] = []  # (parent_idx, depth_after_parent)
    d = init_depth
    while True:
        more = outer_more or bool(pending)
        node, n = _decode_head(n, d, more)
        idx = len(nodes)
        nodes.append(node)
        if node.kind == "app":
            d += node.k
            pending.append((idx, d))
        elif pending:
            parent_idx, parent_d = pending.pop()
            p = nodes[parent_idx]
            nodes[parent_idx] = ExprNode(p.k, "app", idx + 1)
            d = parent_d
        else:
            return tuple(nodes), n


def _encode_one_expr(nodes: tuple[ExprNode, ...], init_depth: int, outer_more: bool, acc: int) -> int:
    if init_depth < 0:
        raise ValueError("context must be >= 0")
    if not nodes:
        raise ValueError("empty expr")
    # Forward pass to compute (d_start, last) for every node and validate tree structure.
    meta: list[tuple[int, bool]] = []
    pending: list[tuple[int, int]] = []  # (parent_idx, depth_after_parent)
    d = init_depth
    closed = False
    for idx, node in enumerate(nodes):
        if closed:
            raise ValueError("trailing nodes")
        if node.k < 0:
            raise ValueError(f"negative lambda count {node.k}")
        last = not (outer_more or bool(pending))
        meta.append((d, last))
        if node.kind == "app":
            d += node.k
            pending.append((idx, d))
        elif node.kind in ("var", "nat"):
            if pending:
                parent_idx, parent_d = pending.pop()
                if nodes[parent_idx].val != idx + 1:
                    raise ValueError("invalid app right index")
                d = parent_d
            else:
                closed = True
        else:
            raise ValueError(f"unknown kind {node.kind}")
    if pending or not closed:
        raise ValueError("unclosed app tree")

    for node, (d_start, last) in zip(reversed(nodes), reversed(meta)):
        k = node.k
        D = d_start + k
        packed = k >= GAMMA
        if last:
            if node.kind == "var":
                if not (0 <= node.val < D):
                    raise ValueError(f"var {node.val} out of range for depth {D}")
                acc = node.val
            elif node.kind == "app":
                acc = (D + 2 * acc) if packed else (D + 3 * acc + 1)
            elif node.kind == "nat":
                if node.val < 0:
                    raise ValueError(f"nat {node.val} must be >= 0")
                acc = (D + 2 * node.val + 1) if packed else (D + 3 * node.val + 2)
            else:
                raise ValueError(f"unknown kind {node.kind}")
        else:
            base = (D + 2) if packed else (D + 3)
            if node.kind == "var":
                if not (0 <= node.val < D):
                    raise ValueError(f"var {node.val} out of range for depth {D}")
                acc = base * acc + node.val
            elif node.kind == "app":
                acc = base * acc + (D if packed else D + 1)
            elif node.kind == "nat":
                if node.val < 0:
                    raise ValueError(f"nat {node.val} must be >= 0")
                q = gamma_encode(node.val, acc)
                acc = base * q + (D + 1 if packed else D + 2)
            else:
                raise ValueError(f"unknown kind {node.kind}")

        if packed:
            acc = gamma_encode(k - GAMMA, acc)

        for depth in range(d_start + min(k, GAMMA) - 1, d_start - 1, -1):
            if last:
                acc = 3 * acc + depth
            else:
                acc = (depth + 3) * acc + depth
    return acc


def decode_eid(eid: int, context: int = 0) -> tuple[ExprNode, ...]:
    if eid < 0 or context < 0:
        raise ValueError("eid and context must be >= 0")
    nodes, rem = _decode_one_expr(eid, context, False)
    assert rem == 0, f"non-zero remainder {rem} for eid={eid}"
    return nodes


def encode_eid(nodes: tuple[ExprNode, ...], context: int = 0) -> int:
    return _encode_one_expr(nodes, context, False, 0)


def decode_fid(fid: int, context: int = 0) -> Func:
    if fid < 0 or context < 0:
        raise ValueError("fid and context must be >= 0")
    k, n1 = gamma_decode(fid)
    s, n2 = gamma_decode(n1)
    m_minus_1, n3 = gamma_decode(n2)
    m = m_minus_1 + 1

    assigns: list[tuple[ExprNode, ...]] = []
    n = n3
    for i in range(s):
        expr, n = _decode_one_expr(n, context + k + i, True)
        assigns.append(expr)

    returns: list[tuple[ExprNode, ...]] = []
    for j in range(m):
        outer_more = j + 1 < m
        expr, n = _decode_one_expr(n, context + k + s, outer_more)
        returns.append(expr)
    assert n == 0, f"non-zero remainder {n} for fid={fid}"
    return Func(k, tuple(assigns), tuple(returns))


def encode_fid(func: Func, context: int = 0) -> int:
    if func.arity < 0 or not func.returns or context < 0:
        raise ValueError("invalid Func")
    k = func.arity
    s = len(func.assigns)
    m = len(func.returns)
    acc = 0
    for j in range(m - 1, -1, -1):
        acc = _encode_one_expr(func.returns[j], context + k + s, j + 1 < m, acc)
    for i in range(s - 1, -1, -1):
        acc = _encode_one_expr(func.assigns[i], context + k + i, True, acc)
    n2 = gamma_encode(m - 1, acc)
    n1 = gamma_encode(s, n2)
    return gamma_encode(k, n1)


def _decode_pid_header(n: int) -> tuple[tuple[int, ...], int]:
    if n < 0:
        raise ValueError("n must be >= 0")
    p, cur = gamma_decode(n)
    pids: list[int] = []
    prev = 0
    for _ in range(p):
        gap, cur = gamma_decode(cur)
        prev += gap + 1
        pids.append(prev)
    return tuple(pids), cur


def _pids_to_gaps(pids: tuple[int, ...]) -> list[int]:
    gaps: list[int] = []
    prev = 0
    for pid in pids:
        if pid <= prev:
            raise ValueError(f"pids must be strictly increasing integers >= 1, got {pids!r}")
        gaps.append(pid - prev - 1)
        prev = pid
    return gaps


def decode_peid(n: int) -> BridgedExpr:
    pids, cur = _decode_pid_header(n)
    expr = decode_eid(cur, context=len(pids))
    return BridgedExpr(pids, expr)


def encode_peid(be: BridgedExpr) -> int:
    gaps = _pids_to_gaps(be.pids)
    acc = encode_eid(be.expr, context=len(be.pids))
    for gap in reversed(gaps):
        acc = gamma_encode(gap, acc)
    return gamma_encode(len(be.pids), acc)


def decode_pfid(n: int) -> BridgedFunc:
    pids, cur = _decode_pid_header(n)
    func = decode_fid(cur, context=len(pids))
    return BridgedFunc(pids, func)


def encode_pfid(bf: BridgedFunc) -> int:
    gaps = _pids_to_gaps(bf.pids)
    acc = encode_fid(bf.func, context=len(bf.pids))
    for gap in reversed(gaps):
        acc = gamma_encode(gap, acc)
    return gamma_encode(len(bf.pids), acc)


def format_eid(nodes: tuple[ExprNode, ...], context: int = 0) -> str:
    def go(idx: int, d: int) -> tuple[str, int]:
        node = nodes[idx]
        d_in = d + node.k
        prefix = "".join(f"λv{d + i}. " for i in range(node.k))
        if node.kind == "var":
            body = f"v{node.val}"
            nxt = idx + 1
        elif node.kind == "nat":
            body = str(node.val)
            nxt = idx + 1
        else:
            ls, r_idx = go(idx + 1, d_in)
            rs, nxt = go(r_idx, d_in)
            if nodes[idx + 1].k > 0:
                ls = f"({ls})"
            if nodes[r_idx].k > 0 or nodes[r_idx].kind == "app":
                rs = f"({rs})"
            body = f"{ls} {rs}"
        return prefix + body, nxt

    s, _ = go(0, context)
    return s


def format_fid(func: Func, context: int = 0) -> str:
    params = ", ".join(f"v{context + i}" for i in range(func.arity))
    lines = [f"function({params}) {{"]
    for i, a in enumerate(func.assigns):
        lines.append(f"    v{context + func.arity + i} = {format_eid(a, context + func.arity + i)}")
    rets = ", ".join(format_eid(r, context + func.arity + len(func.assigns)) for r in func.returns)
    lines.append(f"    return {rets}")
    lines.append("}")
    return "\n".join(lines)


def format_peid(be: BridgedExpr) -> str:
    body = format_eid(be.expr, len(be.pids))
    if not be.pids:
        return body
    bindings = ", ".join(f"v{i}=pid({pid})" for i, pid in enumerate(be.pids))
    return f"use [{bindings}] in {body}"


def format_pfid(bf: BridgedFunc) -> str:
    body = format_fid(bf.func, len(bf.pids))
    if not bf.pids:
        return body
    bindings = ", ".join(f"v{i}=pid({pid})" for i, pid in enumerate(bf.pids))
    return f"use [{bindings}]\n{body}"


# --- Pure-beta + native Church Nat evaluator (De Bruijn index AST) ---

def _to_ast(nodes: tuple[ExprNode, ...], context: int = 0):
    def go(idx: int, d: int):
        node = nodes[idx]
        d_in = d + node.k
        if node.kind == "var":
            term = ("var", d_in - 1 - node.val)
            nxt = idx + 1
        elif node.kind == "nat":
            term = ("nat", node.val)
            nxt = idx + 1
        else:
            lt, r_idx = go(idx + 1, d_in)
            rt, nxt = go(r_idx, d_in)
            term = ("app", lt, rt)
        for _ in range(node.k):
            term = ("lam", term)
        return term, nxt

    t, _ = go(0, context)
    return t


def _shift(t, delta: int, cutoff: int = 0):
    tag = t[0]
    if tag == "nat":
        return t
    if tag == "var":
        return ("var", t[1] + delta) if t[1] >= cutoff else t
    if tag == "lam":
        return ("lam", _shift(t[1], delta, cutoff + 1))
    return ("app", _shift(t[1], delta, cutoff), _shift(t[2], delta, cutoff))


def _subst(t, idx: int, val):
    tag = t[0]
    if tag == "nat":
        return t
    if tag == "var":
        if t[1] == idx:
            return val
        return ("var", t[1] - 1) if t[1] > idx else t
    if tag == "lam":
        return ("lam", _subst(t[1], idx + 1, _shift(val, 1)))
    return ("app", _subst(t[1], idx, val), _subst(t[2], idx, val))


def _step_normal(t):
    tag = t[0]
    if tag in ("var", "nat"):
        return None
    if tag == "lam":
        b = _step_normal(t[1])
        return ("lam", b) if b is not None else None
    f, x = t[1], t[2]
    if f[0] == "lam":
        return _subst(f[1], 0, x)
    if f[0] == "nat":
        n = f[1]
        if n == 0:
            return ("lam", ("var", 0))  # pure-beta: 0 f -> I
        if x[0] == "nat":
            m = x[1]
            if m <= 1:
                return ("nat", m)
            if n <= 64 and m.bit_length() * n <= 4096:
                return ("nat", pow(m, n))
        # Expand (Nat n) f -> lam x. f^n x
        f_sh = _shift(x, 1)
        body = ("var", 0)
        for _ in range(n):
            body = ("app", f_sh, body)
        return ("lam", body)
    f2 = _step_normal(f)
    if f2 is not None:
        return ("app", f2, x)
    x2 = _step_normal(x)
    if x2 is not None:
        return ("app", f, x2)
    return None


def eval_eid(eid: int, max_steps: int = 10_000, context: int = 0):
    t = _to_ast(decode_eid(eid, context), context)
    for steps in range(max_steps):
        nxt = _step_normal(t)
        if nxt is None:
            return t, steps, True
        t = nxt
    return t, max_steps, False


def eval_as_nat(term, max_steps: int = 100_000) -> int | None:
    """Read a pure-beta Church term as an exact Nat via M succ 0."""
    if term[0] == "nat":
        return term[1]
    # Apply to sentinel free vars: succ = Var(1), zero = Var(0)
    cur = ("app", ("app", _shift(term, 2), ("var", 1)), ("var", 0))
    for _ in range(max_steps):
        nxt = _step_normal(cur)
        if nxt is None:
            break
        cur = nxt
    else:
        return None
    count = 0
    while cur[0] == "app" and cur[1] == ("var", 1):
        count += 1
        cur = cur[2]
    return count if cur == ("var", 0) else None


if __name__ == "__main__":
    # Verify gamma bijection on 0..50000
    for n in range(50_000):
        v, r = gamma_decode(n)
        assert gamma_encode(v, r) == n

    # Verify eid-v1 bijection on 0..20000 (context 0 & 1) + large numbers + GAMMA >= 8
    for ctx in (0, 1):
        for n in range(20_000):
            nodes = decode_eid(n, context=ctx)
            assert encode_eid(nodes, context=ctx) == n
    for n in [10**20 + 7, 10**50 + 2, (1 << 100) + 123456789]:
        nodes = decode_eid(n)
        assert encode_eid(nodes) == n
    # Test GAMMA >= 8 explicitly (both terminal and non-terminal left child of App)
    for k in (7, 8, 9, 15, 25):
        for kind, val in [("var", 0), ("var", k - 1), ("nat", 0), ("nat", 42)]:
            # Terminal node with k >= GAMMA
            nodes = (ExprNode(k, kind, val),)
            eid = encode_eid(nodes)
            assert decode_eid(eid) == nodes, f"failed terminal GAMMA roundtrip k={k}, {kind}={val}"
            # Non-terminal left child of App with k >= GAMMA
            left_nodes = (ExprNode(0, "app", 2), ExprNode(k, kind, val), ExprNode(0, "nat", 7))
            eid_l = encode_eid(left_nodes)
            assert decode_eid(eid_l) == left_nodes, f"failed non-terminal GAMMA roundtrip k={k}, {kind}={val}"
        # Terminal App with k >= GAMMA
        app_nodes = (ExprNode(k, "app", 2), ExprNode(0, "var", 0), ExprNode(0, "nat", 7))
        eid = encode_eid(app_nodes)
        assert decode_eid(eid) == app_nodes
        # Non-terminal App as left child of outer App with k >= GAMMA
        nested_app_nodes = (
            ExprNode(0, "app", 4),
            ExprNode(k, "app", 3),
            ExprNode(0, "var", k - 1),
            ExprNode(0, "nat", 5),
            ExprNode(0, "nat", 7),
        )
        eid_na = encode_eid(nested_app_nodes)
        assert decode_eid(eid_na) == nested_app_nodes

    # Verify hardened _encode_one_expr validation
    for bad_nodes, expected_msg in [
        ((), "empty expr"),
        ((ExprNode(1, "var", 0), ExprNode(0, "nat", 0)), "trailing nodes"),
        ((ExprNode(0, "app", 99), ExprNode(1, "var", 0), ExprNode(1, "var", 0)), "invalid app right index"),
        (
            (ExprNode(0, "app", 4), ExprNode(0, "app", 2), ExprNode(1, "var", 0), ExprNode(1, "var", 0), ExprNode(1, "var", 0)),
            "invalid app right index",
        ),
        ((ExprNode(0, "app", 2), ExprNode(1, "var", 0)), "unclosed app tree"),
        ((ExprNode(0, "app", 2),), "unclosed app tree"),
    ]:
        try:
            encode_eid(bad_nodes)
        except ValueError as exc:
            assert expected_msg in str(exc), f"expected {expected_msg!r}, got {exc!r}"
        else:
            raise AssertionError(f"expected ValueError({expected_msg!r}) for {bad_nodes!r}")

    # Verify golden eid-v1 vectors
    assert format_eid(decode_eid(0)) == "λv0. v0"
    assert format_eid(decode_eid(1)) == "(λv0. v0) (λv0. v0)"
    assert format_eid(decode_eid(2)) == "0"
    assert format_eid(decode_eid(3)) == "λv0. λv1. v0"
    assert format_eid(decode_eid(5)) == "1"
    assert format_eid(decode_eid(6)) == "λv0. v0 v0"
    assert format_eid(decode_eid(7)) == "0 (λv0. v0)"
    assert format_eid(decode_eid(8)) == "2"

    # Verify fid-v1 bijection on 0..20000 + golden vectors
    for n in range(20_000):
        fn = decode_fid(n)
        assert encode_fid(fn) == n
    assert decode_fid(0).arity == 0 and len(decode_fid(0).assigns) == 0 and len(decode_fid(0).returns) == 1
    assert decode_fid(1).arity == 1 and format_eid(decode_fid(1).returns[0], 1) == "v0"
    assert decode_fid(2).arity == 0 and len(decode_fid(2).assigns) == 1
    assert decode_fid(4).arity == 0 and len(decode_fid(4).returns) == 2

    # Verify peid-v1 bijection on 0..20000 + invariants + 200-bit multi-PID gaps
    for n in range(20_000):
        be = decode_peid(n)
        assert encode_peid(be) == n
    for n in range(1_000):
        expr = decode_eid(n)
        assert encode_peid(BridgedExpr((), expr)) == 2 * n
    assert decode_peid(1) == BridgedExpr((1,), (ExprNode(0, "var", 0),))
    assert format_peid(decode_peid(0)) == "λv0. v0"
    assert format_peid(decode_peid(1)) == "use [v0=pid(1)] in v0"
    big_pids = (1, (1 << 200) + 17, (1 << 201) + (1 << 100) + 99)
    big_be = BridgedExpr(
        big_pids,
        (ExprNode(0, "app", 2), ExprNode(0, "var", 2), ExprNode(0, "app", 4), ExprNode(0, "var", 0), ExprNode(0, "var", 1)),
    )
    big_peid = encode_peid(big_be)
    assert decode_peid(big_peid) == big_be

    # Verify pfid-v1 bijection on 0..20000 + invariants + 200-bit multi-PID gaps
    for n in range(20_000):
        bf = decode_pfid(n)
        assert encode_pfid(bf) == n
    for n in range(1_000):
        fn = decode_fid(n)
        assert encode_pfid(BridgedFunc((), fn)) == 2 * n
    big_bf = BridgedFunc(big_pids, decode_fid(7, context=len(big_pids)))
    big_pfid = encode_pfid(big_bf)
    assert decode_pfid(big_pfid) == big_bf
    assert format_pfid(BridgedFunc((), decode_fid(0))) == format_fid(decode_fid(0))
    assert format_pfid(big_bf).startswith("use [v0=pid(1), ")

    # Verify PID validation rejects non-positive or non-strictly-increasing PIDs
    for bad_pids in [(0,), (-1,), (1, 1), (5, 3)]:
        for fn_check in (
            lambda bp: encode_peid(BridgedExpr(bp, (ExprNode(0, "nat", 0),))),
            lambda bp: encode_pfid(BridgedFunc(bp, Func(0, (), ((ExprNode(0, "nat", 0),),)))),
        ):
            try:
                fn_check(bad_pids)
            except ValueError:
                pass
            else:
                raise AssertionError(f"expected ValueError for bad pids {bad_pids!r}")

    # Verify pure-beta Church Nat semantics
    t7, _, ok7 = eval_eid(7)
    assert ok7 and t7 == ("lam", ("var", 0))
    assert eval_as_nat(("app", ("nat", 3), ("nat", 2))) == 8
    assert eval_as_nat(("app", ("nat", 2), ("nat", 3))) == 9
    assert eval_as_nat(("app", ("nat", 0), ("nat", 5))) == 1
    assert eval_as_nat(("app", ("nat", 5), ("nat", 0))) == 0
    print("ALL ORACLE CHECKS PASSED!")
