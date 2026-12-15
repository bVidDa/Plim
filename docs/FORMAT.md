# Format Specification (`eid-v1` & `fid-v1`)

- **Expression Format Identifier:** `"eid-v1"`
- **Function Format Identifier:** `"fid-v1"`
- **Gamma Threshold (`GAMMA`):** `8`
- **Floating-Point Arithmetic:** Forbidden (`0` floats anywhere in codecs, evaluators, or verifiers).

This specification defines two exact, deterministic, gapless, duplicate-free bijections:
1. `eid-v1`: $\mathbb{N} \leftrightarrow \mathsf{Expr}(d_0)$ (closed or open $\lambda$-expressions with native `Nat` constants).
2. `fid-v1`: $\mathbb{N} \leftrightarrow \mathsf{Func}$ (functions with $k$ parameters, $s$ sequential local assignments, and $m \ge 1$ outputs).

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

### Affine Property
For every fixed `val >= 0` with $z = \lfloor \log_2(\text{val} + 1) \rfloor$,
$$\text{gamma\_encode}(\text{val}, r) = c_{\text{val}} + 2^{2z + 1} \cdot r.$$

---

## 2. Expression Tree (`Expr`) & `eid-v1` Bijection

An expression is represented as a contiguous preorder array of `Node`:
- `k: u64` — number of consecutive $\lambda$-abstractions immediately wrapping this node (`k >= 0`).
- `kind`:
  - `Var(v: u64)` — bound variable by **De Bruijn level** (`0 <= v < depth`, where `depth` is `d_0` plus the cumulative sum of `k` along the root-to-node path).
    - 0-based De Bruijn index: `idx = depth - 1 - v`.
  - `App { right: usize }` — binary application `L R`. Left child starts at `index + 1`; right child starts at `right`.
  - `Nat(c: BigUint)` — exact natural number constant `c >= 0`.

### 2.1 Hole-Stack Decoding (`decode_eid_holes`)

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

### 2.3 Affine Progression Theorem

Because every non-terminal decision composes affine maps $x \mapsto m x + r$, any partial expression context $F[\square]$ whose sole remaining hole $\square$ sits at the rightmost (terminal) position satisfies:
$$\text{encode\_eid}(F[T]) = a + b \cdot \text{encode\_eid}_{d_{\square}}(T)$$
with exact positive stride $b$ and offset $a$ determined solely by $F$.

---

## 3. Function Tree (`Func`) & `fid-v1` Bijection

A `Pimp` function consists of:
- `arity = k >= 0`: number of input parameters (De Bruijn levels `0 .. k-1`).
- `assigns`: `s >= 0` sequential local bindings (`assigns[i]` is decoded at depth `k + i`, introducing level `k + i`).
- `returns`: `m >= 1` output expressions, each decoded at depth `k + s`.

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

### Context Parameter (`v0.1` vs `v0.2`)
- In **`v0.1`**, `context = 0` (pure closed $\lambda$ + `Nat`).
- In **`v0.2`**, `context = 1` reserves De Bruijn level `0` as the universal Blind bridge primitive `cell(pid, morton_state)` without altering the `eid-v1` or `fid-v1` codec rules.

---

## 4. Golden Reference Vectors (`context = 0`)

### 4.1 `eid-v1` Vectors

| `EID` | Preorder `Node`s | Standard Expression | Normal Form |
|---:|---|---|---|
| `0` | `[Var(k=1, v=0)]` | `λx. x` (`I`) | `λx. x` |
| `1` | `[App(0, right=2), Var(1, 0), Var(1, 0)]` | `I I` | `λx. x` |
| `2` | `[Nat(k=0, c=0)]` | `0` | `0` |
| `3` | `[Var(k=2, v=0)]` | `λx. λy. x` (`K`) | `λx. λy. x` |
| `4` | `[App(0, right=4), App(0, right=2), Var(1,0), Var(1,0), Var(1,0)]` | `(I I) I` | `λx. x` |
| `5` | `[Nat(k=0, c=1)]` | `1` | `1` |
| `6` | `[App(1, right=2), Var(0, 0), Var(0, 0)]` | `λx. x x` (`M`) | `λx. x x` |
| `7` | `[App(0, right=2), Nat(0, 0), Var(1, 0)]` | `0 I` | `λx. x` |
| `8` | `[Nat(k=0, c=2)]` | `2` | `2` |
| `3c + 2` | `[Nat(k=0, c)]` | `c` | `c` |

### 4.2 `fid-v1` Vectors

| `FID` | `(k, s, m)` | Canonical `.xd` Form |
|---:|---|---|
| `0` | `(0, 0, 1)` | `function() { return (x0) => x0 }` |
| `1` | `(1, 0, 1)` | `function(x0) { return x0 }` |
| `2` | `(0, 1, 1)` | `function() { a0 = (x0) => x0; return a0 }` |
| `4` | `(0, 0, 2)` | `function() { return (x0) => x0, (x0) => x0 }` |
| `8 * eid` | `(0, 0, 1)` | `function() { return <EID> }` |
