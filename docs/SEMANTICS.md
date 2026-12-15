# Operational Semantics & Unified `.xd` Surface Language (`Pimp v0.2.0`)

- **Release Version:** `v0.2.0` (core `eid-v1` / `fid-v1` / `peid-v1` / `pfid-v1` codecs remain frozen at `v0.1.0` with zero breaking changes)
- **Dual Execution Engines:** `Limb v0.7.0` (pure-$\beta$ partial evaluator, `Y`-safe optimizer & symbolic tower analyzer) + `Blind v2.7.0` (persistent `Pool`, `RegionIr` fusion, `first_zero_until` & counter-machine accelerator)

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
- **$O(1)$ pure-$\beta$ constant-lambda rule (`n >= 1`):**
  - When a positive Church numeral is applied to a constant abstraction $\lambda\_.\, B$ (binder unused in $B$) or the identity $\lambda x.\, x$:
    $$\mathsf{Nat}(n)\; (\lambda\_.\, B) \;\longrightarrow_\beta\; \lambda\_.\, B \qquad (n \ge 1,\; \text{binder} \notin \mathrm{FV}(B))$$
    (proved exact without $\eta$-conversion by `Pimp.Semantics.nat_const_lam_sound`).
  - Applied across `eval.rs`, `dag.rs`, and `blind_bridge.rs`, this evaluates conditional guards `cond (λ_. then_branch) else_branch` in $O(1)$ steps even for arbitrarily huge condition values (e.g. `cond = 10^50`) without expanding $n$ applications.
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

### 4.3 `T = n`, Guarded `for..while`, and Unbounded `while` Acceleration (Rules B1–B4)
To iterate a Blind machine $P_i$ without stepping through Pimp's $\lambda$-evaluator tick-by-tick:
- **`$step_of($prog)`** compiles to the CPS stepper $\lambda s.\, s\, P_i$, which feeds a Church $W$-tuple state $S = \lambda k.\, k\, v_0 \dots v_{W-1}$ directly into $P_i$ to yield the next state $S' = \lambda k.\, k\, v'_0 \dots v'_{W-1}$.
- **`$tuple(v_0, ..., v_{W-1})`** compiles to the Church $W$-tuple $\lambda k.\, k\, v_0 \dots v_{W-1}$.
- **Rule B1 (Direct bounded `T = n` dispatch):** Whenever a Church numeral `Nat(n)` iterates a recognized CPS stepper over a Church $W$-tuple state $S_0$:
  $$\mathsf{Nat}(n)\; (\lambda s.\, s\, P_i)\; S_0 \;\longrightarrow\; S_n = \lambda k.\; k\; v^{(n)}_0 \dots v^{(n)}_{W-1}$$
  `pimp-eval` dispatches a **single** `Blind::Pool::evaluate(P_i, init, T = n, None)` call (`blind_tn_calls += 1`), routing directly into Blind's `PhaseAtlas`, cycle/fixed-point detection, and linear/polynomial recurrence solvers.
- **Rule B2 (Higher-order stepper fusion):**
  - Curried Church multipliers fuse directly: `Nat(a) (Nat(b) g) x -> Nat(a * b) g x`.
  - Composed steppers recognized by `extract_stepper` — such as `λs. s P_i P_i ... P_i` (multiplicity $m$, produced e.g. by `$twice($twice($step_of($fib)))` after Stage 1 erasure) or `Nat(k) stepper` — fuse their multiplicity $m$ with an outer `Nat(n)` into **one** `Blind::Pool::evaluate` call of length $T = n \cdot m$.
- **Rule B3 (Bounded guarded `for (n) while (r_g)` early-stop acceleration):**
  Whenever `Nat(n)` iterates a recognized guarded Blind stepper over register $g \in \{0, \dots, W - 1\}$:
  $$\mathsf{Nat}(n)\; \big(\lambda s.\; (s\, \pi_g)\; (\lambda\_.\; s\, P_i)\; s\big)\; S_0 \;\longrightarrow\; S_{t^*}$$
  `pimp-eval` dispatches a **single** `Blind::Pool::evaluate(P_i, init, T = n, Some(g))` call (`blind_tn_calls += 1`). Execution stops at the exact first tick $t^* \le n$ where register $r_g = 0$ (accounting for the exact elapsed `res.steps = t^*`), rather than running all $n$ ticks.
- **Rule B4 (Unbounded guarded `while (r_g)` acceleration & certified `EvalStatus::NonTerminating`):**
  Whenever the canonical 11-node Curry fixpoint combinator $Y = \lambda f.\, (\lambda x.\, f\, (x\, x))\, (\lambda x.\, f\, (x\, x))$ drives a recognized guarded Blind stepper over register $g$:
  $$Y\; \big(\lambda \text{rec}.\, \lambda s.\; (s\, \pi_g)\; (\lambda\_.\; \text{rec}\, (s\, P_i))\; s\big)\; S_0$$
  `pimp-eval` queries `Blind::Pool::first_zero_until(P_i, init, horizon = 2^{60}, g)`:
  - `StopResult::Found(0)` $\implies$ returns $S_0$ immediately.
  - `StopResult::Found(t)` ($t > 0$) $\implies$ dispatches one `Blind::Pool::evaluate(P_i, init, T = t, Some(g))` call returning $S_t$.
  - `StopResult::Never` $\implies$ Blind's exact phase/invariant prover certifies that $r_g$ never reaches `0`; Pimp immediately halts with certified **`EvalStatus::NonTerminating`** (`blind_calls += 1`).
  - `StopResult::UpTo(_)` $\implies$ returns `EvalStatus::StepLimit`.
  For general (non-single-PID) `Y` loops — such as Euclidean `$gcd` calling `$divmod` inside `while (b)` — `step_bridged` evaluates the loop state strictly and iterates without building deep unrolled thunk stacks.
- **Zero-conservation $O(1)$ shortcut:** For unguarded `stop = None` calls where all $W$ initial register values are `0`, `BlindRuntime` / `BorrowedBlindRuntime` returns `[0; W]` in $O(1)$ without invoking `Blind::Pool` (`zero_shortcuts += 1`, preserving Blind's exact zero-state conservation invariant).

---

## 5. Unified `.xd` Surface Language (`v0.2.0`)

A single `.xd` file freely mixes Blind TIPL `program` blocks, Pimp `function` definitions (including unified `loop` control flow), `$global` definitions, `import` statements, and `eval` queries inside one shared `$`-prefixed top-level symbol namespace (duplicate `$`-names are rejected).

### 5.1 Lexical Rules
- Top-level symbols (`program`, `function`, global): `$` followed by `[A-Za-z0-9_]+`.
- Local identifiers (parameters, assignments, lambda binders): `[A-Za-z_][A-Za-z0-9_]*`.
- Reserved keywords: `program`, `function`, `return`, `eval`, `import`, `loop`, `for`, `while`.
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

assign_stmt  := IDENT ("," IDENT)* "=" expr       # single or multi-output destructuring / loop binding
param_list   := IDENT ("," IDENT)* ","?
expr_list    := expr ("," expr)* ","?

expr         := "(" IDENT ("," IDENT)* ","? ")" "=>" expr
              | IDENT "=>" expr
              | loop_expr
              | postfix

loop_expr    := "loop" "(" expr_list ")" loop_clause "{" assign_stmt* "return" expr_list "}"
loop_clause  := "for" "(" expr ")" ("while" "(" expr ")")?
              | "while" "(" expr ")"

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
- **Transitive `PID` table merging:** Whenever a function references Blind `program`s directly or transitively through other `$function`s, `$global`s, or `loop` bodies, the compiler computes the sorted union of all referenced `PID`s and remaps every embedded expression's De Bruijn levels capture-free (`remap_expr_levels`).

### 5.4 Unified `loop` Construct & Auto-Canonical Register Permutation
A single orthogonal `loop` construct binds $m \ge 1$ state variables in a function assignment (`s0, ..., s{m-1} = loop(e0, ..., e{m-1}) <clause> { assigns... return r0, ..., r{m-1} }`) and covers all four structured control-flow idioms with **zero breaking changes to `peid-v1`/`pfid-v1`**:

| Idiom | `.xd` Surface Syntax | Lowered Canonical Pure-$\beta$ / Bridged Term | Runtime Dispatch |
|---|---|---|---|
| **Bounded `for`** | `a, b = loop(e0, e1) for (n) { ... return ... }` | `n step s0` | Direct Blind Rule **B1** (`T = n`) or iterative Church iteration |
| **Bounded + guarded `for..while`** | `a, b = loop(e0, e1) for (limit) while (c) { ... return ... }` | `limit (λs. cond(s) (λ_. step s) s) s0` | Direct Blind Rule **B3** (`Pool::evaluate(..., Some(g))`) or guarded iteration |
| **Conditional `if`** | `a, b = loop(a, b) for (1) while (cond) { return b, a }` | `1 (λs. cond (λ_. step s) s) s0` (zero Curry `Y`) | $O(1)$ via `nat_const_lam_sound` (`cond = 0` skips; `cond >= 1` runs once) |
| **Unbounded `while`** | `a, b = loop(a, b) while (b) { q, r = $divmod(a, b); return b, r }` | `Y (λrec s. cond(s) (λ_. rec (step s)) s) s0` | Direct Blind Rule **B4** (`first_zero_until` + certified `NonTerminating`) or strict iterative `Y` |

Key compiler invariants (`pimp-xd::loop_compile`):
1. **Zero format changes:** Every `loop` lowers exclusively to canonical `PEID`/`PFID` lambda + `Nat` + `PID` terms (using the 11-node Curry `Y` combinator only for unbounded `while`), preserving exact bijective roundtripping through `encode_pfid`/`decode_pfid`.
2. **Auto-canonical register permutation for direct Blind loops:** When a `loop` body consists of a single full-state Blind program call `s0, ..., s{W-1} = $prog(s0, ..., s{W-1}); return s0, ..., s{W-1}` where `$prog` has no nonzero constants and `params == outputs` is any permutation of `0..W`, the compiler automatically permutes the initial state tuple `s0` into Blind's canonical register order (`canon[r]`), emits the exact Rule **B1** / **B3** / **B4** direct `PID` stepper, and maps outputs back through `prog.params`. Users can therefore declare natural parameter orders (e.g., `program $fib(a, b, c)`) and still hit single-call `Blind::Pool` acceleration automatically.
3. **Direct CPS continuations & deferred-hoisting safety:** Multi-output destructuring inside a `loop` body (e.g. `q, r = $divmod(a, b)`) compiles directly to a single CPS continuation application `tuple_term (λr_0..r_{W-1}. body)` so `Limb` partial evaluation never duplicates `$divmod`. Zero-argument Blind programs and non-lambda `$global`s referenced inside deferred `loop` / `while` bodies are never eagerly hoisted outside conditional execution.
4. **Arity & binding checks:** `loop` requires at least 1 initial value, matching `inits.len() == returns.len() == lhs.len()`, distinct LHS state names, and must be bound on the RHS of an assignment statement.

### 5.5 Sandboxed Relative `import`
`import "rel/path.xd"` recursively loads definitions from another `.xd` file (native CLI/file runner; disabled on `wasm32`) under strict sandbox rules matching Blind:
- Relative paths only (no leading `/` or `\`, no Windows drive prefixes like `C:`).
- No `..` path traversal components.
- No Windows reserved device names (`CON`, `PRN`, `AUX`, `NUL`, `CONIN$`, `CONOUT$`, `COM1..9`, `LPT1..9`) or invalid path characters/trailing dots/spaces.
- Canonical symlink containment: every resolved path component must remain strictly inside the importing file's canonical directory and name a regular file.
- Import cycle detection (error) and diamond-import deduplication (each canonical file is loaded at most once).

---

## 6. `XdSession` 3-Tier Fast Dispatch & Dual-Engine Pipeline (`v0.2.0`)

In `Pimp v0.2.0`, `XdSession` (`pimp-xd::runtime`) maintains a single persistent `Blind::Pool`, a warm `EvalSession` (`Limb::Engine` + `DagEngine`), cached `RegionIr`s (`ir_by_pid`), and pre-compiled zero-closure `FastBlindPlan`s (`pimp-eval::blind_fuse`) for every fusible `$function`, routing every evaluation through a deterministic **3-tier dispatch pipeline**:

```text
  .xd source ──▶ parse + compile ──▶ XdSession (warm EvalSession + persistent Pool + FastBlindPlan cache)
                                            │
    ┌───────────────────────────────────────┴────────────────────────────────────────┐
    ▼                                       ▼                                        ▼
  Tier 0A: Pure Pimp                   Tier 0B: Direct FastBlindPlan            Tier 1 & 2: Bridged Pipeline
  (pids.is_empty())                    (saturated $prog or cached $fn)          (higher-order / composed / while)
    │                                       │                                        │
    ▼                                       ▼                                        ▼
  EvalSession::eval_expr_fast          eval_fast_plan on persistent Pool        Stage 1: Limb v0.7.0 Partial Eval
  - Nat-free -> Limb Engine            - Zero lambda closures                   - Abstract Curry Y at Var(p)
  - Nat-bearing -> DagEngine           - <= 1 Blind::Pool::evaluate call        - Abstract Nat(c) at p + has_y
  - Auto DAG & symbolic escalation     - fused_blind_hit = true                 - Erase closures without unrolling Y
                                                                                - Restore Nat(c) & Curry Y
                                                                                     │
                                                                                     ▼
                                                                                Tier 1: try_fuse_expr_to_plan
                                                                                - Inline first-order PID pipelines
                                                                                - 3-pass TIPL optimizer:
                                                                                  (liveness, move coalesce, cone prune)
                                                                                - Intern RegionIr -> 1 Pool call!
                                                                                     │ (if higher-order / while)
                                                                                     ▼
                                                                                Tier 2: BorrowedBlindRuntime (persistent Pool)
                                                                                - Rules B1/B2 (T=n), B3 (for..while),
                                                                                  B4 (while + certified NonTerminating),
                                                                                  A (T=1 CPS), C (pure-beta + const-lam)
```

### 6.1 Stage 1 `Y`-Abstraction in `Limb` (`limb_bridge.rs`)
Before invoking `Limb::Engine::normalize_tree` (50,000 steps / 65,536 nodes) or `normalize_dag_tree`, `prepare_for_limb` scans for canonical 11-node Curry `Y` subtrees (`is_curry_y_at`) and abstracts every occurrence into a single opaque free variable at `Var(context)` (shifting `Nat` abstraction levels to `nat_base = context + has_y` and preserving opaque `PID`s at `0..context`). `Limb` then erases all surrounding higher-order combinators (`$twice`, `$compose`, `$mul`, currying, dead code) without ever unrolling `Y` or unfolding any `Nat`, and `restore_from_limb` restores `Nat(c)` leaves and `Y` subtrees losslessly at each local depth.

### 6.2 `FastBlindPlan` `RegionIr` Fusion (`blind_fuse.rs`)
Both at `$function` definition time (`try_build_func_plan`) and after Stage 1 `Limb` partial evaluation (`try_fuse_expr_to_plan`), `pimp-eval::blind_fuse` recognizes first-order compositions of Blind `PID`s (including multi-call pipelines such as `$poly(x, y) = $add($mul(x, x), y)` or `$quot_and_rem_plus_one`) and lowers them into a single zero-closure `FastBlindPlan` (`SinglePid` or `Fused`):
- Reconstructs remapped TIPL AST nodes from each referenced `RegionIr` (`region_to_nodes`), wires inputs/constants/outputs, and runs a **3-pass TIPL optimizer** (`optimize_fused_nodes`):
  1. Backward liveness pruning (`live_rows`)
  2. Single-use move coalescing (`coalesce_moves`)
  3. Flat L0 cone dead-op pruning (`cone_prune_flat` via `blind_ir::prune_cone_dead_ops`)
- Interns the fused `RegionIr` in the persistent `Blind::Pool` so every call executes in **1 `Blind::Pool::evaluate` call** with zero closure allocation (`fused_blind_hit = true`).
- Canonical `Blind` `PID` encoding of a fused plan is deferred lazily on demand (`compile_plan_to_pid` / `XdSession::compile_function_to_pid`), adding zero encoding overhead on hot execution paths.

### 6.3 Standalone Symbolic Tower Analysis
For standalone pure `LID` symbolic analysis (`pimp symbolic-lid <LID>`), `pimp-eval::eval_lid_symbolic` decodes the `LID` directly into a Pimp `Expr`, translates any `Nat`s via `NatToLimb::BalancedBinary`, and invokes `Limb`'s symbolic tower engine (`Engine::symbolic_tree`), reporting exact labels, `mod_7`, `mod_1000`, and DAG work units.
