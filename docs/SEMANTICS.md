# Operational Semantics & `.xd` Surface Language (`Pimp v0.1`)

## 1. Core Philosophy

`Pimp` fuses the two universes of `Limb` (pure-$\beta$ $\lambda$-calculus) and `Blind` (canonical TIPL counter machines) under three strict invariants:
1. **Zero floating-point arithmetic (`0` floats).** All numbers are exact arbitrary-precision naturals (`BigUint`).
2. **Zero built-in arithmetic operators.** Addition, multiplication, subtraction, and custom operations are expressed through pure $\lambda$-functions (and in `v0.2`, through Blind `PID`s).
3. **Pure-$\beta$ semantics without $\eta$-conversion.** `I` (`λx. x`) is `I`, and `1` (`Nat(1)`) is `1`; they are distinct normal forms even though they behave identically on two arguments (`I f x = f x = 1 f x`).

---

## 2. Operational Semantics of `EID` (Pure-$\beta$ + Native Church `Nat`)

An `EID` expression has 4 syntactic forms: `Var(v)`, `Lam(body)`, `App(f, x)`, and `Nat(n)`.

### 2.1 Exact Church-Numeral Semantics for `Nat(n)`
Semantically, every natural literal `Nat(n)` denotes the Church numeral
$$\llbracket \mathsf{Nat}(n) \rrbracket = \lambda f.\, \lambda x.\, f^n(x).$$

Normal-order (leftmost-outermost) $\beta$-reduction obeys:
1. **Standard $\beta$-rule:**
   $$(\lambda x.\, M)\, N \;\longrightarrow_\beta\; M[x := N]$$
2. **Native Church $\beta$-rules (exact, zero $\eta$):**
   - **Zero applied to 1 argument:**
     $$\mathsf{Nat}(0)\, f \;\longrightarrow_\beta\; \lambda x.\, x \quad (= I)$$
   - **Positive `n >= 1` applied to 2 arguments:**
     $$\mathsf{Nat}(n)\, f\, x \;\longrightarrow_\beta\; \underbrace{f(f(\dots f}_{n \text{ times}}(x)\dots))$$
   - **Positive `n >= 1` applied to 1 argument (when normalizing under head):**
     $$\mathsf{Nat}(n)\, f \;\longrightarrow_\beta\; \lambda x.\, f^n(x)$$
     (Note: `Nat(n)` alone is a value / weak head normal form and does **not** expand to $\lambda f.\,\lambda x.\, f^n(x)$ unless applied!)

### 2.2 Fast-Path Exact Accelerations (Sound w.r.t. Pure-$\beta$)
Because `Nat(n)` represents a Church numeral, an evaluator may apply exact algebraic shortcuts whenever they produce the **exact same normal form** (or exact `Nat` readout):
- **Direct Church exponentiation (`n >= 1`, `m >= 0`):**
  - `Nat(0) Nat(m) -> I` (exact pure-$\beta$: `(λf x. x) m = λx. x = I`; note: NOT `Nat(1)` in pure-$\beta$!).
  - `Nat(n) Nat(0) -> Nat(0)` for all `n >= 1` (`0^n = 0`: `(λf x. f^n x)(λg y. y) = λx. (λg y. y)^n x = λx y. y = Nat(0)`).
  - `Nat(n) Nat(m) -> Nat(m^n)` for `n >= 1, m >= 2` (exact $\beta$-normal form equals Church `m^n`!).
  - `Nat(n) Nat(1) -> Nat(1)` for `n >= 1` (`(λf x. f^n x)(λg y. g y) = λx y. x y = Nat(1)`).
  - **Double-check `Nat(1) Nat(m)`:** `(λf x. f x)(λg y. g^m y) = λx. (λg y. g^m y) x = λx y. x^m y = Nat(m)`! Exact even without $\eta$!
- **Church readout (`eval_as_nat`):**
  To read any expression `M` as a natural number (when `M` represents a Church numeral, including `I` for `1`), reduce `M` directly if it is `Nat(n)`, or evaluate `M succ_marker 0` where `succ_marker` increments a native `BigUint` counter in $O(1)$ per tick (collapsing any `Nat(k) succ_marker acc -> acc + k` in $O(1)$!).
  - Check: `Nat(0) succ 0 = 0`, `I succ 0 = 1`, `Nat(1) succ 0 = 1`, `add(2, 3) succ 0 = 5`, `Nat(3) Nat(2) succ 0 = 8`!

---

## 3. Semantics of `FID` (Sequential Assignments & Multi-Output)

A function `Func(k, [A_0, ..., A_{s-1}], [R_0, ..., R_{m-1}])` applied to `k` argument expressions `(arg_0, ..., arg_{k-1})` evaluates as:
1. Bind levels `0..k-1` to `arg_0 .. arg_{k-1}`.
2. For `i = 0..s-1`: bind level `k + i` to `A_i` (with sharing/memoization so reusing `a_i` multiple times never recomputes `A_i`!).
3. Return the `m`-tuple of values `(R_0, ..., R_{m-1})`.

### Lowering `m == 1` to Pure `EID`
Any single-output `FID` (`m == 1`) lowers canonically and losslessly into a single closed `EID`:
$$\lambda x_0 \dots \lambda x_{k-1}.\; (\lambda a_0.\, (\lambda a_1.\, \dots (\lambda a_{s-1}.\, R_0)\, A_{s-1} \dots)\, A_1)\, A_0.$$
Because every `a_i` is bound once by a $\lambda$ and applied to `A_i`, call-by-need / DAG sharing preserves $O(1)$ evaluation per assignment even inside pure `EID`.

---

## 4. `.xd` Functional Surface Syntax (`Pimp v0.1`)

`Pimp` extends the `.xd` naming discipline from `Blind`:
- Function and global names start with `$` followed by `[A-Za-z0-9_]+` (e.g. `$add`, `$mul`, `$demo`).
- Local parameters and assignment names start with `[A-Za-z_]` followed by `[A-Za-z0-9_]*`.
- Comments start with `#` to end of line.
- Natural literals are non-negative decimal integers (`0`, `1`, `42`, `100000000000000000000`).

### Grammar
```text
script   := (func_def | global_def | eval_stmt)*
func_def := "function" "$"IDENT "(" param_list? ")" "{"
                assign_stmt*
                "return" expr_list
            "}"
          | "function" "$"IDENT "(" param_list? ")" "=" expr

assign_stmt := IDENT "=" expr
global_def  := "$"IDENT "=" expr
eval_stmt   := "eval" expr

expr     := lam_expr | app_expr
lam_expr := "(" param_list ")" "=>" expr
app_expr := atom ( "(" expr_list ")" | atom )*
atom     := NAT | IDENT | "$"IDENT | "(" expr ")"
```

### Currying & Call Sugar
- Multi-argument calls `f(a, b, c)` desugar strictly left-associatively to `((f a) b) c`.
- Multi-parameter lambdas `(a, b) => body` desugar to `λa. λb. body`.
- Calling a previously defined `$g` inside another function:
  - In **direct interpretation**, `$g` resolves from the live function environment without expanding its tree.
  - In **standalone compilation** to a single `EID` or `FID`:
    - If `$g` is referenced once, it is inlined cleanly.
    - If `$g` is referenced multiple times, it is bound once via a local assignment (in `FID`) or a sharing $\beta$-redex `(λg. body) <compiled $g>` (in `EID`), preventing exponential tree blowup.

---

## 5. `v0.2` Bridge Roadmap (Reserved, Not Active in `v0.1`)

When `Blind` integration is enabled in `v0.2` (`context = 1`):
- De Bruijn level `0` is pre-bound to **`cell`**:
  - `cell 0 s -> s` (empty program = identity)
  - `cell p s -> morton_W(step_{T=1}(p, unmorton_W(s)))` for `p >= 1`
  - `cell p 0 -> 0` naturally (Blind conservation invariant)
- Calling a Blind `$program(s)` desugars to `cell PID_program s` (partial application `cell PID_program` is a 1-argument function `s -> s'`).
- **Dual-Engine Acceleration Rule:**
  $$\mathsf{Nat}(n)\; (\mathsf{cell}\; \mathsf{Nat}(p))\; \mathsf{Nat}(s) \;\longrightarrow\; \mathsf{Nat}(\text{morton}_W(\text{Blind.evaluate}(p,\, \text{unmorton}_W(s),\, T = n)))$$
  routing bounded iterations directly into `Blind`'s `Pool` / `PhaseAtlas` / recurrence accelerators.
