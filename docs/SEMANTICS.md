# Operational Semantics & Unified `.xd` Surface Language (`Pimp v0.1.0`)

- **Specification Version:** `v0.1.0` (frozen)
- **Dual Execution Engines:** `Limb v0.7.0` (pure-$\beta$ partial evaluator & symbolic tower analyzer) + `Blind v2.7.0` (`Pool` / `RegionIr` counter-machine accelerator)

---

## 1. Core Philosophy

`Pimp` unifies the two canonical computable universes of **Limb** (pure-$\beta$ $\lambda$-calculus, `LID`) and **Blind** (canonical TIPL counter machines, `PID`) under four strict invariants:
1. **Zero floating-point arithmetic (`0` floats).** Every number is an exact arbitrary-precision natural (`u64`, `BigUint`, or symbolic `SymNat`).
2. **Zero built-in arithmetic operators.** There is no `+`, `-`, `*`, `/`, or `^` syntax in `.xd`. Arithmetic is expressed either as pure Church $\lambda$-functions or as imported canonical Blind TIPL `program`s.
3. **Pure-$\beta$ semantics without $\eta$-conversion.** `I` (`λx. x`) and `1` (`Nat(1)` $\equiv \lambda f.\,\lambda x.\, f x$) are distinct $\beta$-normal forms (`Pimp.Semantics.id_ne_one`) even though they agree extensionally on two arguments (`I f x = f x = 1 f x`).
4. **Canonical integer identity.** Every pure or bridged expression, function, and Blind program compiles to an exact, gapless natural-number ID (`EID`, `FID`, `PEID`, `PFID`, `PID`).

---

## 2. Pure-$\beta$ + Native Church `Nat` + `SymNat` + `Repeat` Fusion

### 2.1 Exact Pure-$\beta$ + Church `Nat` Reduction
An `EID` expression has 4 syntactic constructors: `Var(v)`, `Lam(body)`, `App(f, x)`, and `Nat(n)`. Semantically, every natural literal `Nat(n)` denotes the Church numeral
$$\llbracket \mathsf{Nat}(n) \rrbracket = \lambda f.\, \lambda x.\, f^n(x).$$

Normal-order (leftmost-outermost) $\beta$-reduction obeys:
1. **Standard $\beta$-rule:**
   $$(\lambda x.\, M)\, N \;\longrightarrow_\beta\; M[x := N]$$
2. **Native Church $\beta$-rules (exact, zero $\eta$):**
   - **Zero applied to 1 argument:**
     $$\mathsf{Nat}(0)\, f \;\longrightarrow_\beta\; \lambda x.\, x \quad (= I)$$
     *(Crucially `I`, not `Nat(1)`, preserving pure-$\beta$ honesty.)*
   - **Positive `n >= 1` applied to 2 arguments:**
     $$\mathsf{Nat}(n)\, f\, x \;\longrightarrow_\beta\; \underbrace{f(f(\dots f}_{n \text{ times}}(x)\dots))$$
   - **Positive `n >= 1` applied to 1 argument:**
     $$\mathsf{Nat}(n)\, f \;\longrightarrow_\beta\; \lambda x.\, f^n(x)$$
     `Nat(n)` unapplied is already a value / $\beta$-normal form and does **not** eagerly unfold.

### 2.2 Sound Algebraic Fast Paths (Machine-Checked in `Pimp.Semantics`)
- **Direct Church exponentiation (`n >= 1`, `m >= 0`):**
  - `Nat(0) Nat(m) -> I` (`Pimp.Semantics.zero_apply_eq_id`)
  - `Nat(n) Nat(0) -> Nat(0)` for all $n \ge 1$ (`0^n = 0`)
  - `Nat(n) Nat(1) -> Nat(1)` for all $n \ge 1$ (`1^n = 1`)
  - `Nat(1) Nat(m) -> Nat(m)` (`m^1 = m`, exact without $\eta$)
  - `Nat(n) Nat(m) -> Nat(m^n)` for $n \ge 1, m \ge 2$ (`Pimp.Semantics.church_exp_sound`)
- **$O(1)$ Church readout (`eval_as_nat` / `AddK` & `Acc`):**
  To read any expression `M` as an exact natural number, return `n` immediately if `M = Nat(n)`, or normalize `M AddK(1) Acc(0)` where:
  - `Nat(n) AddK(k) -> AddK(n * k)`
  - `AddK(k) Acc(v) -> Acc(v + k)`
  Thus `0 -> 0`, `I -> 1`, `Nat(1) -> 1`, `$add(a, b) -> a + b`, `$mul(a, b) -> a * b`, and `$pow(m, n) -> m^n` without unary expansion.

### 2.3 Symbolic Exact Naturals (`SymNat`) & Hash-Consed DAG `Repeat` Fusion
In `pimp-eval`'s hash-consed iterative DAG evaluator (`DagEngine`):
- **`SymNat`** represents exact naturals in three tiers: `Small(u64)`, `Big(Arc<BigUint>)`, and symbolic `Expr(Arc<SymExpr>)` (`Add`, `Mul`, `Pow` with a maintained bit-length lower bound `bits_lb`):
  - Arithmetic folds eagerly into `Small`/`Big` up to `MAX_EAGER_BITS = 8192` bits.
  - Above 8,192 bits, operations construct exact symbolic trees with zero truncation (including nested exponent collapse `(a^b)^c = a^(b * c)`).
  - Exact modular reduction `SymNat::modulo(m)` uses a generalized Euler totient chain (`euler_totient` via deterministic `u64` Miller-Rabin + Pollard's rho), evaluating towers such as $2^{2^{50331648}} \bmod 7 = 2$ in microseconds.
- **`Repeat(k, f)` fusion:**
  - `DagNode::Repeat(SymNat, DagId)` represents the $k$-fold composition $f^k$ without unfolding $k$ applications.
  - Composed Church iterations fuse multiplicatively:
    $$\mathsf{Nat}(a)\; (\mathsf{Nat}(b)\; f)\; x \;\longrightarrow\; \mathsf{Repeat}(a \cdot b,\, f)\; x \;\equiv\; f^{a \cdot b}(x)$$
    (proved sound in pure-$\beta$ by `Pimp.Semantics.repeat_compose_sound`).
  - Adjacent repeats over the same function fuse additively: `Repeat(a, f) (Repeat(b, f) x) -> Repeat(a + b, f) x`, and `Repeat(k, AddK(c)) -> AddK(k * c)`.
  - Cycle detection runs directly on the hash-consed memoization cache (`CacheEntry::InProgress` $\implies$ `DagStatus::Cycle`).

---

## 3. Semantics of `FID` (Sequential Assignments & Multi-Output)

A function `Func(k, [A_0, ..., A_{s-1}], [R_0, ..., R_{m-1}])` applied to `k` arguments `(arg_0, ..., arg_{k-1})` evaluates as:
1. Bind levels `context .. context + k - 1` to `arg_0 .. arg_{k-1}`.
2. For `i = 0..s-1`: evaluate `A_i` once in the current environment and bind level `context + k + i` (sharing prevents recomputing `A_i` when referenced multiple times).
3. Return the `m`-tuple of values `(R_0, ..., R_{m-1})`.

### Canonical Lowering
- **Single-output (`m == 1`)** lowers losslessly into a single `EID` / `PEID` (`lower_single_output` / `lower_bridged_single_output`):
  $$\lambda x_0 \dots \lambda x_{k-1}.\; (\lambda a_0.\, (\lambda a_1.\, \dots (\lambda a_{s-1}.\, R_0)\, A_{s-1} \dots)\, A_1)\, A_0.$$
- **Multi-output (`m >= 2`)** lowers to a CPS Church $m$-tuple when destructured inside another function:
  $$\lambda x_0 \dots \lambda x_{k-1}.\; (\lambda a_0.\, \dots (\lambda a_{s-1}.\, (\lambda k.\, k\, R_0 \dots R_{m-1}))\, A_{s-1} \dots)\, A_0.$$

---

## 4. Imported Blind `PID` CPS Semantics & `T = n` Acceleration

In `peid-v1` / `pfid-v1`, De Bruijn levels `0 .. p - 1` address the strictly increasing positive Blind `PID` table $P_0 < \dots < P_{p-1}$. During bridged evaluation (`BTerm`), these slots are represented as explicit capture-free `BTerm::Pid(i)` nodes so De Bruijn shifting and substitution never capture or disturb imported machines.

### 4.1 CPS Church-$W$-Tuple Semantics (`T = 1`, Rule A)
Every Blind program $P_i$ has a canonical register width $W = \text{ir}_i.\text{width}$ (registers ordered by canonical first appearance in the TIPL tree). When saturated with $W$ natural-number register arguments $v_0, \dots, v_{W-1}$, $P_i$ executes one logical Blind tick and returns a **Church $W$-tuple continuation**:
$$P_i\; v_0\; v_1 \dots v_{W-1} \;\longrightarrow\; \lambda k.\; k\; v'_0\; v'_1 \dots v'_{W-1}$$
where $(v'_0, \dots, v'_{W-1}) = \mathsf{Blind.Pool.evaluate}(P_i,\, [v_0, \dots, v_{W-1}],\, T = 1)$.

### 4.2 Automatic Constant-Init, Scratch Disposal & Multi-Output Sharing
A Blind `program $name(p_0, ..., p_{a-1}) { 0=[out_0, ...] c=[const_0, ...] <TIPL> }` declares only its logical parameters, declared output registers (`0=[...]`), and nonzero initial constants (`c=[...]`); any remaining registers in the TIPL tree are scratch registers.
- **Automatic register wiring:** Calling `$name(e_0, ..., e_{a-1})` fills all $W$ canonical register slots automatically:
  - each parameter register receives its compiled argument $e_j$,
  - each constant register receives `Nat(c)`,
  - every scratch register receives `Nat(0)`.
- **Automatic scratch disposal:**
  - Single-output Blind programs (`outputs.len() == 1`) wrap the CPS call with the projection combinator $\lambda r_0 \dots r_{W-1}.\, r_{\text{out}_0}$, returning only the declared output and discarding all scratch registers.
  - Explicit 0-based projection `$prog(args).idx` applies $\lambda r_0 \dots r_{W-1}.\, r_{\text{out}_{\text{idx}}}$.
- **Multi-output sharing:** Destructuring `q, r = $divmod(a, b)` compiles into:
  1. One local assignment binding the raw CPS $W$-tuple: `\0tuple = P_i ...`
  2. One projection assignment per bound variable: `q = \0tuple (λr_0..r_{W-1}. r_{out_0})`, `r = \0tuple (λr_0..r_{W-1}. r_{out_1})`.
  Because `\0tuple` is evaluated once in the sequential environment, `$divmod` runs **once** for both `q` and `r`. Likewise, any single-output `$global`, `$function`, or `$program` referenced $\ge 2$ times in a function body is lifted automatically to a shared local assignment before user assignments.

### 4.3 `T = n` State-Loop Acceleration (Rules B1 & B2)
To iterate a Blind machine $P_i$ for $n$ logical ticks without stepping through Pimp's $\lambda$-evaluator $n$ times:
- **`$step_of($prog)`** compiles to the CPS stepper $\lambda s.\, s\, P_i$, which feeds a Church $W$-tuple state $S = \lambda k.\, k\, v_0 \dots v_{W-1}$ directly into $P_i$ to yield the next state $S' = \lambda k.\, k\, v'_0 \dots v'_{W-1}$.
- **`$tuple(v_0, ..., v_{W-1})`** compiles to the Church $W$-tuple $\lambda k.\, k\, v_0 \dots v_{W-1}$.
- **Direct `T = n` dispatch (Rule B1):** Whenever a Church numeral `Nat(n)` iterates a recognized CPS stepper over a Church $W$-tuple state $S_0$:
  $$\mathsf{Nat}(n)\; (\lambda s.\, s\, P_i)\; S_0 \;\longrightarrow\; S_n = \lambda k.\; k\; v^{(n)}_0 \dots v^{(n)}_{W-1}$$
  `pimp-eval` dispatches a **single** `Blind::Pool::evaluate(P_i, init, T = n)` call (`blind_tn_calls += 1`), routing directly into Blind's `PhaseAtlas`, cycle/fixed-point detection, and linear/polynomial recurrence solvers.
- **Higher-order stepper fusion (Rules B1 & B2):**
  - Curried Church multipliers fuse directly: `Nat(a) (Nat(b) g) x -> Nat(a * b) g x`.
  - Composed steppers recognized by `extract_stepper` — such as `λs. s P_i P_i ... P_i` (multiplicity $m$, produced e.g. by `$twice($twice($step_of($fib)))` after Stage 1 erasure) or `Nat(k) stepper` — fuse their multiplicity $m$ with an outer `Nat(n)` into **one** `Blind::Pool::evaluate` call of length $T = n \cdot m$.
- **Zero-conservation $O(1)$ shortcut:** If all $W$ initial register values are `0`, `BlindRuntime::step_n` returns `[0; W]` in $O(1)$ without invoking `Blind::Pool` (`zero_shortcuts += 1`, preserving Blind's exact zero-state conservation invariant).

---

## 5. Unified `.xd` Surface Language (`v0.1.0`)

A single `.xd` file freely mixes Blind TIPL `program` blocks, Pimp `function` definitions, `$global` definitions, `import` statements, and `eval` queries inside one shared `$`-prefixed top-level symbol namespace (duplicate `$`-names are rejected).

### 5.1 Lexical Rules
- Top-level symbols (`program`, `function`, global): `$` followed by `[A-Za-z0-9_]+`.
- Local identifiers (parameters, assignments, lambda binders): `[A-Za-z_][A-Za-z0-9_]*`.
- Natural literals: exact arbitrary-precision decimal integers `[0-9]+`.
- Comments: `#` through end of line (respected inside both Pimp code and Blind `program` blocks).
- **Strict JS-like call syntax (zero whitespace juxtaposition):** Every call requires explicit parentheses `f(a, b)`, `f()`, or curried `f(a)(b)`. Writing `f a` is a syntax error.

### 5.2 Grammar
```text
script       := (stmt (NEWLINE | ";")*)*

stmt         := "import" STRING_LIT
              | "program" "$"IDENT "(" param_list? ")" "{" <Blind TIPL block> "}"
              | "function" "$"IDENT "(" param_list? ")" "=" expr
              | "function" "$"IDENT "(" param_list? ")" "{" assign_stmt* "return" expr_list "}"
              | "$"IDENT "=" expr
              | "eval" expr
              | expr

assign_stmt  := IDENT ("," IDENT)* "=" expr       # single or multi-output destructuring
param_list   := IDENT ("," IDENT)* ","?
expr_list    := expr ("," expr)* ","?

expr         := "(" IDENT ("," IDENT)* ","? ")" "=>" expr
              | IDENT "=>" expr
              | postfix

postfix      := atom ( "(" expr_list? ")" | "." NAT )*
atom         := NAT | IDENT | "$"IDENT | "(" expr ")"
```

### 5.3 Desugaring & Built-In Forms
- **Curried calls:** `f(a, b, c)` desugars strictly left-associatively to `((f a) b) c`; `f()` compiles as `f` (or invokes a 0-argument Blind program with its constants/scratch).
- **Lambdas:** `(a, b) => body` desugars to `λa. λb. body`; `x => body` desugars to `λx. body`.
- **Projections (`.idx`):** `$divmod(100, 7).1`, `$linear_pair(6, 7).1`, `$dup(7).1`, or `$tuple(a, b).0` project the 0-based output `idx`.
- **Bridge forms:**
  - `$step_of($prog)` $\mapsto \lambda s.\, s\, P_i$ (requires a Blind `program` target).
  - `$tuple(e_0, ..., e_{W-1})` $\mapsto \lambda k.\, k\, e_0 \dots e_{W-1}$.
- **Transitive `PID` table merging:** Whenever a function references Blind `program`s directly or transitively through other `$function`s/`$global`s, the compiler computes the sorted union of all referenced `PID`s and remaps every embedded expression's De Bruijn levels capture-free (`remap_expr_levels`).

### 5.4 Sandboxed Relative `import`
`import "rel/path.xd"` recursively loads definitions from another `.xd` file (native CLI/file runner; disabled on `wasm32`) under strict sandbox rules matching Blind:
- Relative paths only (no leading `/` or `\`, no Windows drive prefixes like `C:`).
- No `..` path traversal components.
- No Windows reserved device names (`CON`, `PRN`, `AUX`, `NUL`, `CONIN$`, `CONOUT$`, `COM1..9`, `LPT1..9`) or invalid path characters/trailing dots/spaces.
- Canonical symlink containment: every resolved path component must remain strictly inside the importing file's canonical directory and name a regular file.
- Import cycle detection (error) and diamond-import deduplication (each canonical file is loaded at most once).

---

## 6. Two-Stage Dual-Engine Execution Pipeline

When evaluating a compiled `BridgedExpr` (`pids: [P_0..P_{p-1}]`, `expr` at `context = p`), `pimp-xd` executes a deterministic two-stage pipeline (collecting `DualEngineStats`):

```text
  .xd source ──▶ parse + compile ──▶ BridgedExpr { pids (p), expr }
                                           │
                                           ▼
  ┌─────────────────────────────────────────────────────────────────────┐
  │ Stage 1: Limb v0.7.0 Partial Evaluation (opt-out via --no-limb)     │
  │  1. NatToLimb::AbstractAsFree abstracts k distinct Nat(c) leaves    │
  │     at base_level = p  ──▶  limb_codec::Node tape at context = p+k  │
  │     (levels 0..p-1 = opaque PIDs; levels p..p+k-1 = opaque Nats)    │
  │  2. limb_eval::Engine::normalize_tree (50,000 steps / 65,536 nodes) │
  │     erases higher-order combinators ($twice, $compose, $mul, etc.)  │
  │     without unfolding any Nat or inspecting any PID.                │
  │  3. substitute_abstracted_nats restores exact BigUint Nat leaves    │
  │     (on budget/cycle fallback, preserves original expr untouched).  │
  └─────────────────────────────────────────────────────────────────────┘
                                           │ residual BridgedExpr
                                           ▼
  ┌─────────────────────────────────────────────────────────────────────┐
  │ Stage 2: Blind v2.7.0 Pool Execution & T = n Acceleration           │
  │  1. BlindRuntime interns pre-lowered RegionIr for each PID in pids  │
  │     (or analyzes PID via Blind::Pool::analyze).                     │
  │  2. eval_bridged_with_runtime normalizes BTerm with:                │
  │     - Rule B1/B2: fused Nat(n) * stepper -> single T = n*m call     │
  │     - Rule A:     saturated P_i v_0..v_{W-1} -> T = 1 CPS W-tuple   │
  │     - Rule C:     pure-beta + Church Nat + AddK/Acc O(1) readout    │
  │  3. Emits EvaluatedValue(s) + DualEngineStats telemetry.            │
  └─────────────────────────────────────────────────────────────────────┘
```

For standalone pure `LID` symbolic analysis (`pimp symbolic-lid <LID>`), `pimp-eval::eval_lid_symbolic` decodes the `LID` directly into Pimp `Expr`, translates any `Nat`s via `NatToLimb::BalancedBinary`, and invokes `Limb`'s symbolic tower engine (`Engine::symbolic_tree`), reporting exact labels, `mod_7`, `mod_1000`, and DAG work units.
