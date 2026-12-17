# Format Specification (`Pimp-PLIM v0.6.0` — `eid-v1`, `fid-v1`, `peid-v1`, `pfid-v1`)

- **Release Version:** `Pimp-PLIM v0.6.0` (GitHub / local repository: [`Plim`](https://github.com/bVidDa/Plim); codec bijections `eid-v1`, `fid-v1`, `peid-v1`, `pfid-v1` remain frozen at `v0.1.0` with zero breaking changes)
- **Expression Format Identifier:** `"eid-v1"`
- **Function Format Identifier:** `"fid-v1"`
- **Bridged Expression Format Identifier:** `"peid-v1"`
- **Bridged Function Format Identifier:** `"pfid-v1"`
- **Gamma Threshold (`GAMMA`):** `8`
- **Floating-Point Arithmetic:** Forbidden (`0` floats anywhere in codecs, evaluators, or verifiers).

This specification defines four exact, deterministic, gapless, duplicate-free bijections over $\mathbb{N}$:
1. `eid-v1`: $\mathbb{N} \leftrightarrow \mathsf{Expr}(d_0)$ — closed or open pure-$\beta$ $\lambda$-expressions with native `Nat` constants.
2. `fid-v1`: $\mathbb{N} \leftrightarrow \mathsf{Func}(d_0)$ — functions with $k \ge 0$ parameters, $s \ge 0$ sequential local assignments, and $m \ge 1$ outputs.
3. `peid-v1`: $\mathbb{N} \leftrightarrow (\vec{P},\, \mathsf{Expr}(|\vec{P}|))$ — expressions bridged to a canonical sorted table of positive Blind `PID`s ($1 \le P_0 < \dots < P_{p-1}$).
4. `pfid-v1`: $\mathbb{N} \leftrightarrow (\vec{P},\, \mathsf{Func}(|\vec{P}|))$ — functions bridged to a canonical sorted table of positive Blind `PID`s.

It also defines the lossless `EID <-> LID` interoperability regimes and single-pass canonical pure-$\beta$ `PID / PEID / FID / PFID -> LID` compilation (with optional `--opt` and certified pure-$\beta$ `--golf` compression) targeting **Limb-TILC** ([`Limb`](https://github.com/bVidDa/Limb), `v1.1.0`, `nuevo-lambda`) and bridging **Blind-TIPL** ([`Blind`](https://github.com/bVidDa/Blind), `v3.1.0`).

---

## 1. Shared Building Block: Prefix-Free Elias-Gamma (`gamma_decode` / `gamma_encode`)

`gamma` is a strict bijection $\mathbb{N} \leftrightarrow \mathbb{N} \times \mathbb{N}$:

### Decode `gamma_decode(n) -> (val, rem)`
```text
p   = n + 1
z   = v_2(p)                         // number of trailing zero bits of p
t   = (p >> (z + 1)) mod 2^z         // next z bits above sentinel 1-bit
val = (2^z - 1) + t
rem = p >> (2*z + 1)
```

### Encode `gamma_encode(val, rem) -> n`
```text
block = val + 1
z     = floor(log2(block))           // bit_len(block) - 1
t     = block - 2^z
p     = 2^z + (t << (z + 1)) + (rem << (2*z + 1))
n     = p - 1
```

### Exact Algebraic Properties
- **Affine Law:** For every fixed $\text{val} \ge 0$ with $z = \lfloor \log_2(\text{val} + 1) \rfloor$,
  $$\text{gamma\_encode}(\text{val}, r) = \text{gamma\_encode}(\text{val}, 0) + 2^{2z + 1} \cdot r.$$
- **Zero Law:** $\text{gamma\_encode}(0, r) = 2r$ and $\text{gamma\_decode}(2r) = (0, r)$.

---

## 2. Expression Tree (`Expr`) & `eid-v1` Bijection

An expression is represented as a contiguous preorder array of `Node`:
- `k: u64` — number of consecutive $\lambda$-abstractions immediately wrapping this node (`k >= 0`).
- `kind`:
  - `Var(v: u64)` — bound variable by **De Bruijn level** (`0 <= v < depth`, where `depth` is `d_0` plus the cumulative sum of `k` along the root-to-node path).
    - 0-based De Bruijn index: `idx = depth - 1 - v`.
  - `App { right: usize }` — binary application `L R`. Left child starts at `index + 1`; right child starts at `right`.
  - `Nat(c: BigUint)` — exact natural number constant `c >= 0`.

### 2.1 Hole-Stack Decoding (`decode_eid`)

Decoding consumes a single natural number `n >= 0` over a non-empty stack of open holes. At each hole with binder depth `d`, let `more = true` if at least one more hole remains on the stack after popping this one, and `more = false` if this is the final (terminal) hole.

#### Prefix Header (`< 8` consecutive $\lambda$s)
For `k = 0..8`:
- **If `more == true`:**
  `(q, r) = divmod(n, d + 3)`
  - `r < d`     $\to$ `Node(k, Var(r))`, remaining state `n = q`.
  - `r == d`    $\to$ `Lam`, increment `d += 1`, `n = q`, continue loop.
  - `r == d+1`  $\to$ `Node(k, App)`, push right hole at depth `d`, continue into left hole at depth `d` with `n = q`.
  - `r == d+2`  $\to$ `(c, h) = gamma_decode(q)`, emit `Node(k, Nat(c))`, remaining state `n = h`.
- **If `more == false` (terminal hole):**
  - If `n < d`: emit `Node(k, Var(n))`, done (`n = 0`).
  - Else `(q, r) = divmod(n - d, 3)`:
    - `r == 0` $\to$ `Lam`, increment `d += 1`, `n = q`, continue loop.
    - `r == 1` $\to$ `Node(k, App)`, push right hole at depth `d`, continue into left hole at depth `d` with `n = q`.
    - `r == 2` $\to$ emit `Node(k, Nat(q))`, done (`n = 0`).

#### Run-Length Elias-Gamma Header (`>= 8` consecutive $\lambda$s)
If the loop consumes all `8` `Lam` steps without emitting a node:
```text
(extra, h) = gamma_decode(n)
k_total    = 8 + extra
D          = d + extra
```
After the gamma jump, the next constructor cannot be `Lam` (maximality of the $\lambda$-run):
- **If `more == true`:**
  `(q, r) = divmod(h, D + 2)`
  - `r < D`     $\to$ `Node(k_total, Var(r))`, remaining state `n = q`.
  - `r == D`    $\to$ `Node(k_total, App)`, push right hole at depth `D`, continue into left hole at depth `D` with `n = q`.
  - `r == D+1`  $\to$ `(c, h2) = gamma_decode(q)`, emit `Node(k_total, Nat(c))`, remaining state `n = h2`.
- **If `more == false`:**
  - If `h < D`: emit `Node(k_total, Var(h))`, done (`n = 0`).
  - Else `(q, r) = divmod(h - D, 2)`:
    - `r == 0` $\to$ `Node(k_total, App)`, push right hole at depth `D`, continue into left hole at depth `D` with `n = q`.
    - `r == 1` $\to$ emit `Node(k_total, Nat(q))`, done (`n = 0`).

### 2.2 Encoding (`encode_eid`)

Encoding is the exact right-to-left reverse of the affine steps above. Starting from `acc = 0`, visit preorder nodes in reverse order (recording for each node its entry depth `d_start` and whether it occupied a terminal hole `last`), updating `acc`:
1. Payload at `D = d_start + k`, with `packed = (k >= 8)`:
   - If `last`:
     - `Var(v)` $\to$ `acc = v`
     - `App` $\to$ `acc = D + 2*acc` if `packed` else `D + 3*acc + 1`
     - `Nat(c)` $\to$ `acc = D + 2*c + 1` if `packed` else `D + 3*c + 2`
   - If `!last`, let `base = D + 2` if `packed` else `D + 3`:
     - `Var(v)` $\to$ `acc = base*acc + v`
     - `App` $\to$ `acc = base*acc + (D if packed else D + 1)`
     - `Nat(c)` $\to$ `q = gamma_encode(c, acc)`, `acc = base*q + (D + 1 if packed else D + 2)`
2. If `packed`: `acc = gamma_encode(k - 8, acc)`.
3. For `depth` from `d_start + min(k, 8) - 1` down to `d_start`:
   - If `last`: `acc = 3*acc + depth`
   - If `!last`: `acc = (depth + 3)*acc + depth`

### 2.3 Affine Progression Theorem & Closed-Form `Nat` Law

- **Closed-Form `Nat` Law (`context = 0`):** $\text{encode\_eid}(\mathsf{Nat}(c), 0) = 3c + 2$ for every $c \in \mathbb{N}$.
- **Affine Progression Theorem:** Because every non-terminal decision composes affine maps $x \mapsto m x + r$, any partial expression context $F[\square]$ whose sole remaining hole $\square$ sits at the rightmost (terminal) position satisfies:
  $$\text{encode\_eid}(F[T]) = a + b \cdot \text{encode\_eid}_{d_{\square}}(T)$$
  with exact positive stride $b$ and offset $a$ determined solely by $F$. In `Pimp-PLIM v0.6.0`, `crates/pimp-eval/src/affine.rs` exploits this theorem via **94 pure-$\beta$ (zero-$\eta$) affine progression rules** (e.g., `36*q + 1` $\leftrightarrow$ `I T`, `18*q + 7` $\leftrightarrow$ `0 T`, `72*q + 33` $\leftrightarrow$ `λv0. 0 T`, formally proved in `Pimp.Affine`) to resolve `68.93%` of `0..100,000` with zero AST decode and zero evaluation.

---

## 3. Function Tree (`Func`) & `fid-v1` Bijection

A `Pimp` function at initial binder depth `context` consists of:
- `arity = k >= 0`: number of input parameters (De Bruijn levels `context .. context + k - 1`).
- `assigns`: `s >= 0` sequential local bindings (`assigns[i]` is decoded at depth `context + k + i`, introducing level `context + k + i`).
- `returns`: `m >= 1` output expressions, each decoded at depth `context + k + s`.

### Decode `decode_fid(fid: Nat, context: u64)`
1. `(k, n1) = gamma_decode(fid)`
2. `(s, n2) = gamma_decode(n1)`
3. `(m_minus_1, n3) = gamma_decode(n2)`, `m = m_minus_1 + 1`
4. Initialize the `eid-v1` hole stack in execution order (top of stack first):
   - `s` assignment holes at depths `context + k, context + k + 1, ..., context + k + s - 1` (all `more = true`).
   - `m` return holes at depth `context + k + s` (the first `m - 1` have `more = true`; the last has `more = false`).
5. Decode all `s + m` expressions from `n3` using the exact `eid-v1` hole-stack decoder.

### Encode `encode_fid(func, context)`
1. Encode the `s + m` expressions right-to-left using the exact `eid-v1` reverse encoder (only the final expression `returns[m - 1]` has `last = true` at its root), yielding `n3`.
2. `n2 = gamma_encode(m - 1, n3)`
3. `n1 = gamma_encode(s, n2)`
4. `fid = gamma_encode(k, n1)`

### Context Parameter & Wrapper Law
- **Wrapper Law:** For any closed `EID`, `FID(8 * eid)` decodes to `(k = 0, s = 0, m = 1)` returning `EID(eid)`, because three nested `gamma_encode(0, _)` wrappers multiply by $2^3 = 8$.
- **Context Depth:** Standalone pure `eid-v1` / `fid-v1` use `context = 0`. Bridged `peid-v1` / `pfid-v1` (Section 4) decode/encode their inner `Expr` / `Func` at `context = p`, reserving De Bruijn levels `0 .. p - 1` for the $p$ imported Blind `PID`s without changing any `eid-v1` or `fid-v1` codec rule.

---

## 4. `peid-v1` & `pfid-v1` Bridge Bijections

`peid-v1` (`BridgedExpr`) and `pfid-v1` (`BridgedFunc`) extend `eid-v1` and `fid-v1` with a canonical, duplicate-free, strictly increasing table of positive Blind program IDs (`PID`s):
$$1 \le P_0 < P_1 < \dots < P_{p-1} \qquad (p \ge 0).$$

Each imported program $P_i$ is bound at De Bruijn level $i \in \{0, \dots, p - 1\}$ (displayed as `P0..P{p-1}` in JS/`.xd` notation and `v0..v{p-1}` in raw lambda notation).

### 4.1 Non-Negative Delta-Gap Representation
Strict positivity and strict monotonicity ($1 \le P_0 < P_1 < \dots < P_{p-1}$) biject identically onto $p$ unconstrained non-negative gaps $g_0, \dots, g_{p-1} \in \mathbb{N}$:
$$g_0 = P_0 - 1, \qquad g_i = P_i - P_{i-1} - 1 \quad (1 \le i < p).$$
Reconstruction walks forward from $\text{prev} = 0$:
$$P_i = \text{prev} + g_i + 1, \qquad \text{prev} \leftarrow P_i.$$

### 4.2 Exact Decode (`decode_peid` / `decode_pfid`)
```text
(p, cur) = gamma_decode(n)
pids     = []
prev     = 0
for _ in 0..p:
    (g, cur) = gamma_decode(cur)
    prev     = prev + g + 1
    pids.push(prev)

// peid-v1:
expr = decode_eid(cur, context = p)
return BridgedExpr { pids, expr }

// pfid-v1:
func = decode_fid(cur, context = p)
return BridgedFunc { pids, func }
```

### 4.3 Exact Encode (`encode_peid` / `encode_pfid`)
```text
// Validate 1 <= P_0 < P_1 < ... < P_{p-1} (reject P_i == 0 or P_i <= P_{i-1})
p = pids.len()

// peid-v1:
acc = encode_eid(expr, context = p)
// pfid-v1:
acc = encode_fid(func, context = p)

for i from p - 1 down to 0:
    gap = (pids[0] - 1) if i == 0 else (pids[i] - pids[i - 1] - 1)
    acc = gamma_encode(gap, acc)

return gamma_encode(p, acc)
```

### 4.4 Canonical Bridge Laws & Affine Progression Preservation
1. **Empty-Table Embedding (`p = 0`):** Because `gamma_encode(0, x) = 2x`, every pure expression or function occupies the exact even integers:
   $$\mathsf{PEID}([],\, E) = 2 \cdot \mathsf{EID}(E), \qquad \mathsf{PFID}([],\, F) = 2 \cdot \mathsf{FID}(F).$$
   Conversely, every odd integer has $p \ge 1$ imported Blind `PID`s.
2. **Smallest Bridged Expression:**
   $$\mathsf{PEID}(1) = ([1],\; \mathsf{Var}(0)) \quad (\text{canonical JS: } \texttt{[P0=PID(1)] P0}).$$
   Proof: `gamma_decode(1) = (1, 0)` gives $p = 1$; `gamma_decode(0) = (0, 0)` gives $g_0 = 0 \implies P_0 = 1$ and body `cur = 0`; `decode_eid(0, context = 1)` hits the terminal-hole check `0 < 1` and emits `Node(k = 0, Var(0))`.
3. **Affine Progression Preservation:** Because every `gamma_encode(v, r) = c_v + 2^{2z(v)+1} \cdot r` is strictly affine in `r` with a power-of-two stride, fixing any valid PID table $\vec{P} = [P_0, \dots, P_{p-1}]$ with gaps $g_0, \dots, g_{p-1}$ induces an exact affine map on the inner ID:
   $$\text{encode\_peid}(\vec{P}, E) = A_{\vec{P}} + B_{\vec{P}} \cdot \text{encode\_eid}_p(E),$$
   $$\text{encode\_pfid}(\vec{P}, F) = A_{\vec{P}} + B_{\vec{P}} \cdot \text{encode\_fid}_p(F),$$
   with exact stride
   $$B_{\vec{P}} = 2^{2 z(p) + 1} \cdot \prod_{i=0}^{p-1} 2^{2 z(g_i) + 1}, \qquad z(v) = \lfloor \log_2(v + 1) \rfloor.$$
   Composing with `eid-v1`'s terminal-hole Affine Progression Theorem (Section 2.3) preserves exact affine progressions for any rightmost expression hole $F[\square]$ inside a bridged expression or function.

---

## 5. `EID <-> LID` & Canonical `PID / PEID / FID / PFID -> LID` Interop (`Limb-TILC`)

`Limb-TILC` ([`Limb`](https://github.com/bVidDa/Limb), `v1.1.0`, `nuevo-lambda`, `limb_codec::Node` / `limb_codec::Rank`) defines a pure-$\beta$ $\lambda$-calculus bijection with no native `Nat` leaf. `Pimp-PLIM` provides lossless, zero-float preorder interop (`pimp_codec::interop`), single-pass canonical pure-$\beta$ compilation from every Blind and Pimp ID family into closed `Limb` terms (`pimp_codec::pid_compile` / `pid_compile_opt`, encoding directly via `limb_codec::{encode, format_blc}` with zero redundant compilation or `EID` roundtrips), and certified pure-$\beta$ `--golf` compression (`pimp_eval::prove_bridge`, using `GolfResult::link_steps()`):

### 5.1 `Limb -> Pimp` (`limb_nodes_to_pimp` / `lid_to_eid`)
Exact 1-to-1 embedding for every `context >= 0`: every `limb_codec::Node` maps directly to `pimp_codec::Node` (`APP` $\mapsto$ `NodeKind::App { right }`, variable level `v` $\mapsto$ `NodeKind::Var(v)`), preserving `k` and preorder jump indices identically.

### 5.2 `Pimp -> Limb` (`pimp_to_limb_nodes` / `eid_to_lid`)
Parameterized by `NatToLimb`, providing a strict `Nat`-free baseline plus three translation regimes for `NodeKind::Nat(c)` leaves:

| Mode (`NatToLimb`) | Handling of `Nat(c)` | Complexity & Depth | Primary Use Case |
|---|---|---|---|
| `Reject` | Returns `Err(InteropError::NatRejected)` | $O(|E|)$ | Exact inverse of `lid_to_eid` on `Nat`-free expressions (`lid_to_eid` $\circ$ `eid_to_lid` = `id`). |
| `Unfold { max_nat }` | Exact pure-$\beta$ Church numeral $\lambda f.\,\lambda x.\, f^c x$ for $c \le \text{max\_nat}$; else `Err(NatTooLarge)` | $O(c)$ nodes, depth $O(c)$ | CLI `eid-to-lid` (default `max_nat = 256`) and exact `limb_codec::decode_church` validation. |
| `BalancedBinary` | `0, 1, 2` directly as $\lambda f.\,\lambda x.\, f^c x$; for $c \ge 3$, splits $c = \text{hi} \cdot 2^{\lfloor \text{bits}(c)/2 \rfloor} + \text{lo}$ using pure-$\beta$ `add` ($\lambda f.\,\lambda x.\, (\text{hi}'\, f)\, (\text{lo}\, f\, x)$), `mul` ($\lambda f.\, \text{hi}\, (2^h\, f)$), and `pow` ($h\, 2$) | $O(\log c)$ nodes, app depth $O(\log \log c) \ll 64$ | Feeding arbitrarily large Pimp `Nat`s (e.g., $10^{20}$) into `Limb::symbolic_tree`. |
| `AbstractAsFree { nat_table, base_level }` | Deduplicates distinct `Nat(c)` leaves into `nat_table`, replaces each with free variable `base_level + idx`, and shifts original levels $\ge \text{base\_level}$ up by `nat_table.len()` (capture-free) | $O(|E|)$ nodes, $O(1)$ per `Nat` | Stage 1 `Limb` partial evaluation at `limb_context = context + nat_table.len()`, preserving opaque PIDs `0..context` and reversing losslessly via `substitute_abstracted_nats`. |

### 5.3 Canonical `PID / PEID / FID / PFID -> LID` Compilation

Every Blind TIPL program (`PID >= 1`), bridged expression (`PEID`), pure function (`FID`), and bridged function (`PFID`) compiles deterministically into a closed, zero-$\eta$, pure-$\beta$ `Limb` preorder tape (`Vec<limb_codec::Node>`) and exact canonical `LID` (`limb_codec::Rank`) via `pimp_codec::pid_compile` (`wasm32`-clean, zero floats):

- **`blind_nodes_to_limb_nodes(nodes)` / `pid_to_limb_nodes(pid)` / `pid_to_lid(pid)`:**
  - Decodes `pid >= 1` via `blind_codec::decode`, validates register disjointness and call-header restrictions, computes canonical width $W = \max(\text{reg}) + 1$, and compiles to a closed pure-$\beta$ Church CPS term of type:
    $$\lambda r_0 \dots \lambda r_{W-1}.\; \lambda k.\; k\, v'_0 \dots v'_{W-1}$$
    matching Pimp's exact CPS $W$-tuple convention (`SEMANTICS.md` Section 4.1).
  - Covers **all 18 ordinary TIPL row shapes** (`|sources| ∈ {1, 2}`, `|guards| ∈ {0, 1, 2}`, `|targets| ∈ {0, 1, 2}`):
    - *Unguarded 1-source transfers* (`|sources| = 1, |guards| = 0`): symbolic `RegVal` (`Zero` / `Var` / `Sum`) tracking compiles linear moves, clears, copies, and sums directly into normal-form Church additions with **zero auxiliary helper combinators** (e.g., canonical 3-register `$add` `(0||2); (1||2)` compiles directly to **`19` normal-form `limb_codec::Node`s**: $\lambda r_0\, r_1\, r_2\, k.\; k\, (\lambda f\, x.\, x)\, (\lambda f\, x.\, x)\, (\lambda f\, x.\, r_2\, f\, (r_0\, f\, (r_1\, f\, x)))$).
    - *Guarded 1-source & 2-source delta rows* (`|guards| >= 1` or `|sources| = 2`): lazily binds only the actually referenced pure-$\beta$ Church combinators (`Succ`, `Add`, `IsPos = λn. n (λ_. true) false`, `And = λp q. p q false`, Kleene's 11-node `Pred = λn f x. n (λg h. h (g f)) (λu. x) (λu. u)`, `Sub = λa b. b Pred a`) in a single outer `let`-chain, using the exact saturating-subtraction identity $\min(a, b) = a - (a - b)$ (`Pimp.PidCompile.delta_min_identities`).
  - Covers **all 4 bounded `CALL` block shapes** (`|timer| = 1`, `|guard| ∈ {0, 1}`, `|counter| ∈ {0, 1}`):
    - *Unguarded `CALL`* (`[t ...]` / `[t||c ...]`): iterates the active-register CPS body tuple directly via Church numeral `t step init` (`Pimp.PidCompile.blind_call_unguarded_sound`), zeroing `t` and adding `t` to `c` when present.
    - *Guarded `CALL`* (`[t|g ...]` / `[t|g|c ...]`): threads remaining timer `rem` (and optional counter `cnt`) inside the active CPS state tuple, branching each tick on `IsPos(g)` and updating `rem := Pred(rem)` / `cnt := Succ(cnt)` only when the guard holds.
- **`peid_to_limb_nodes(be, strat)` / `peid_to_lid(be, strat)`:**
  - Compiles every imported `PID` $P_0 < \dots < P_{p-1}$ to closed Limb tapes $L_0, \dots, L_{p-1}$ and binds them around the translated body (`pimp_to_limb_nodes(&be.expr, p, strat)`):
    $$((\lambda P_0 \dots \lambda P_{p-1}.\; \langle \text{expr} \rangle)\; L_0) \dots L_{p-1}.$$
  - When `p == 0`, returns the translated inner expression directly with zero wrapper nodes.
- **`fid_to_limb_nodes(func, ctx, strat)` (and `FID -> LID` via `limb_codec::encode` / `pfid_to_lid` with `pids = []`):**
  - Single-output (`m == 1`): lowers via `lower_single_output` and translates with `pimp_to_limb_nodes`.
  - Multi-output (`m >= 2`): wraps returns in a CPS $m$-tuple continuation $\lambda x_0 \dots x_{k-1}.\; (\text{assigns}\dots)\; (\lambda \text{cont}.\; \text{cont}\, R_0 \dots R_{m-1})$.
- **`pfid_to_limb_nodes(bf, strat)` / `pfid_to_lid(bf, strat)`:**
  - Composes `fid_to_limb_nodes` with the same `((λP_0..P_{p-1}. <func>) L_0) ... L_{p-1}` binding envelope, encoding directly to a closed `limb_codec::Rank` (`LID`).
- **Certified pure-$\beta$ `--golf` compression (`Limb::golf_tree` + `Links.lean`):**
  - Available via CLI (`pimp pid-to-lid <PID> [--golf] [--metric nodes|blc|lid|rank] [--max-steps|--steps N] [--max-nodes|--nodes N] [--au] [--json]` and `pimp peid-to-lid <PEID> [max_nat] [--golf] [--metric nodes|blc|lid|rank] [--max-steps|--steps N] [--max-nodes|--nodes N] [--au] [--json]`, emitting JSON both with and without `--golf`) and RPC (`compile_pid` with `"golf": true`, `"metric": "nodes"|"blc"|"lid"|"rank"`, `"max_steps"`/`"steps"`, `"max_nodes"`/`"nodes"`, and `"enable_au"`).
  - Applies **pure-$\beta$ only (zero $\eta$-conversion)** compression through `Limb-TILC`'s `golf_tree`, reporting `before_nodes`, `after_nodes`, `before_blc_bits`, `after_blc_bits`, `compressed_lid`, `blc`, `lam`, `steps`, and an optional `Links.lean` equivalence certificate (`links_lean_cert`). Bit-for-bit `Limb == Blind` semantic parity before and after `--golf` is regression-tested in `speed_parity` Suite D.

---

## 6. Golden Reference Vectors & Formal Verification

### 6.1 `eid-v1` Vectors (`context = 0`)

| `EID` | Preorder `Node`s | Canonical Lambda (`format_expr`) | Normal Form |
|---:|---|---|---|
| `0` | `[Var(k=1, v=0)]` | `λv0. v0` (`I`) | `λv0. v0` |
| `1` | `[App(0, right=2), Var(1, 0), Var(1, 0)]` | `(λv0. v0) (λv0. v0)` (`I I`) | `λv0. v0` |
| `2` | `[Nat(k=0, c=0)]` | `0` | `0` |
| `3` | `[Var(k=2, v=0)]` | `λv0. λv1. v0` (`K`) | `λv0. λv1. v0` |
| `4` | `[App(0, right=4), App(0, right=2), Var(1,0), Var(1,0), Var(1,0)]` | `(λv0. v0) (λv0. v0) (λv0. v0)` | `λv0. v0` |
| `5` | `[Nat(k=0, c=1)]` | `1` | `1` |
| `6` | `[App(1, right=2), Var(0, 0), Var(0, 0)]` | `λv0. v0 v0` (`M`) | `λv0. v0 v0` |
| `7` | `[App(0, right=2), Nat(0, 0), Var(1, 0)]` | `0 (λv0. v0)` (`0 I`) | `λv0. v0` |
| `8` | `[Nat(k=0, c=2)]` | `2` | `2` |
| `3c + 2` | `[Nat(k=0, c)]` | `c` | `c` |

### 6.2 `fid-v1` Vectors (`context = 0`)

| `FID` | `(k, s, m)` | Canonical `.xd` / JS Form (`format_func_js`) |
|---:|---|---|
| `0` | `(0, 0, 1)` | `function() { return (v0) => v0 }` |
| `1` | `(1, 0, 1)` | `function(x0) { return x0 }` |
| `2` | `(0, 1, 1)` | `function() { a0 = (v0) => v0; return a0 }` |
| `4` | `(0, 0, 2)` | `function() { return (v0) => v0, (v0) => v0 }` |
| `8 * eid` | `(0, 0, 1)` | `function() { return <EID(eid)> }` |

### 6.3 `peid-v1` Vectors

| `PEID` | `pids` | Inner `EID` (at `context = p`) | Canonical JS Form (`format_bridged_expr`) |
|---:|---|---:|---|
| `0` | `[]` | `0` (`ctx=0`) | `(v0) => v0` |
| `1` | `[1]` | `0` (`ctx=1`) | `[P0=PID(1)] P0` |
| `2` | `[]` | `1` (`ctx=0`) | `((v0) => v0)((v0) => v0)` |
| `3` | `[1, 2, 3]` | `0` (`ctx=3`) | `[P0=PID(1), P1=PID(2), P2=PID(3)] P0` |
| `4` | `[]` | `2` (`ctx=0`) | `0` |
| `5` | `[1, 2]` | `0` (`ctx=2`) | `[P0=PID(1), P1=PID(2)] P0` |
| `6` | `[]` | `3` (`ctx=0`) | `(v0, v1) => v0` |
| `7` | `[1, 2, 3, 4, 5, 6, 7]` | `0` (`ctx=7`) | `[P0=PID(1), ..., P6=PID(7)] P0` |
| `9` | `[2]` | `0` (`ctx=1`) | `[P0=PID(2)] P0` |
| `10` | `[]` | `5` (`ctx=0`) | `1` |
| `2 * eid` | `[]` | `eid` (`ctx=0`) | `<EID(eid)>` |

### 6.4 `pfid-v1` Vectors

| `PFID` | `pids` | `(k, s, m)` | Canonical JS Form (`format_bridged_func`) |
|---:|---|---|---|
| `0` | `[]` | `(0, 0, 1)` | `function() { return (v0) => v0 }` |
| `1` | `[1]` | `(0, 0, 1)` | `[P0=PID(1)] function() { return P0 }` |
| `2` | `[]` | `(1, 0, 1)` | `function(x0) { return x0 }` |
| `3` | `[1, 2, 3]` | `(0, 0, 1)` | `[P0=PID(1), P1=PID(2), P2=PID(3)] function() { return P0 }` |
| `4` | `[]` | `(0, 1, 1)` | `function() { a0 = (v0) => v0; return a0 }` |
| `5` | `[1, 2]` | `(0, 0, 1)` | `[P0=PID(1), P1=PID(2)] function() { return P0 }` |
| `8` | `[]` | `(0, 0, 2)` | `function() { return (v0) => v0, (v0) => v0 }` |
| `9` | `[2]` | `(0, 0, 1)` | `[P0=PID(2)] function() { return P0 }` |
| `2 * fid` | `[]` | from `FID(fid)` | `<FID(fid)>` |

### 6.5 Machine-Checked Lean `4.37.0` Proof Suite

All core codec bijections, pure-$\beta$ fast-path operational rules, canonical `PID -> LID` compilation combinators, and `eid-v1` affine progression laws in this specification are formally verified in Lean `4.37.0` (root `lean-toolchain` pinned to `leanprover/lean4:v4.37.0`, matching `Blind-TIPL` and `Limb-TILC`) under `lean/Pimp/` (**9 modules**, **71 audited theorems**, **`3.75 s`** full build & audit, **`0` warnings**, **0 `sorry` / `sorryAx`**, **0 custom axioms**):

| Lean Module | Audited Theorems | Scope |
|---|---:|---|
| `Pimp.Gamma` | `5` | `gammaDecode_gammaEncode`, `gammaEncode_gammaDecode`, `gammaEncode_affine`, `gammaEncode_zero`, `gammaDecode_even`. |
| `Pimp.Eid` | `14` | `decodeHead_encodeHead`, `encodeHead_decodeHead`, `decodeHead_valid` across all 4 regimes (`more ∈ {false, true}` × `k < 8` / `k ≥ 8`), `eid_nat_closed_form`, `decodeHead_nat_closed_form`, golden vectors `golden_eid_0..8`. |
| `Pimp.Fid` | `7` | `decodeFidHeader_encodeFidHeader`, `encodeFidHeader_decodeFidHeader`, `fid_wrapper_law` (`FID(8 * eid)`), golden vectors `golden_fid_0, 1, 2, 4`. |
| `Pimp.Peid` | `8` | `decodePidTable_encodePidTable`, `encodePidTable_decodePidTable`, `decodePidTable_valid`, `peid_empty_law`, `decodePidTable_empty`, `peid_one_pid`, `decodePfidHeader_encodePfidHeader`, `encodePfidHeader_decodePfidHeader`. |
| `Pimp.Semantics` | `10` | `zero_apply_eq_id`, `id_ne_one`, `normal_I`, `church_normal`, `church_apply`, `church_add_sound`, `church_mul_sound`, `church_exp_sound`, `repeat_compose_sound`, `nat_const_lam_sound` (`Nat(n >= 1) (λ_. b) ->* λ_. b`). |
| `Pimp.PidCompile` | `10` | `church_succ_sound`, `church_is_pos_zero`, `church_is_pos_succ`, `church_and_sound`, `church_pred_sound`, `church_sub_sound`, `delta_min_identities`, `church_tuple3_select`, `blind_add_pid_sound`, `blind_call_unguarded_sound`. |
| `Pimp.Affine` | `17` | `beta_id_apply`, `beta_ii_apply`, `beta_zero_apply_any`, `beta_k_apply`, `beta_lam_zero_apply`, plus exact `eid-v1` affine progression & decode-inverse theorems for `36*q + 1` (`I T`), `18*q + 7` (`0 T`), and `72*q + 33` (`λv0. 0 T`). |
| `Pimp.Format` & `Pimp.Audit` | *(gates)* | Aggregate `#print axioms` verification modules (all 71 theorems) enforced automatically by `scripts/verify_lean.ps1` and `scripts/verify_all.ps1`. |
