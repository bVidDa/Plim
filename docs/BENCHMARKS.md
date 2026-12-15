# End-to-End Benchmarks & Reproducible Demonstrations (`Pimp v0.2.0`)

All demonstrations run with **zero floating-point arithmetic (`0` floats)**, **zero built-in arithmetic operators**, and exact arbitrary-precision `BigUint` / `SymNat` evaluation across the **`XdSession` 3-tier fast dispatch** (`EvalSession` + `Limb v0.7.0` `Y`-safe partial evaluation + persistent `Blind v2.7.0` `Pool` & `FastBlindPlan` `RegionIr` fusion).

Build the optimized CLI once from the repository root:

```powershell
$env:RUSTC_WRAPPER = ""
cargo build --release -p pimp-cli
```

---

## Summary Table (`Pimp v0.2.0`)

| Demonstration | Command | Key Workload | Key Measured Result | Wall Time |
|---|---|---|---|---:|
| Hybrid Blind + Pimp Arithmetic (`FastBlindPlan` Fusion) | `pimp run examples/arithmetic_hybrid.xd --stats` | 5 Blind TIPL programs (`$dup`, `$add`, `$sub`, `$mul`, `$divmod`) + higher-order combinators | **All 6 evals fused to `blind_calls = 1 (t1=1, tn=0)`** (`42`, `64`, `16`, `54`, `(9, 3)`, `2`) | `9 ms` |
| Unified `loop`, Guarded Early-Stop & Euclidean GCD | `pimp run examples/loops_and_gcd.xd --stats` | Bounded `for`, conditional `for (1) while`, Rule B3 Collatz, unbounded `while` Euclidean `$gcd` | `$fib_loop(10)=55`, `$fib_loop(100)=354224848179261915075`, Rule B3 stop at `t=14` in 1 call, `$gcd` in 3 `$divmod` calls | `39 ms` |
| Higher-Order Fibonacci Acceleration | `pimp run examples/higher_order_fib.xd --stats` | `T = 16,000` via `$mul(1000, 4)($twice($twice($step_of($fib))), ...)` | `limb_steps = 13`, `limb_nodes = 31 -> 21`, `blind_calls = 1 (tn=1)`, exact 3,344-digit `F_16000` | `6 ms` |
| Trillion-Step Collatz & Counter Acceleration | `pimp run examples/collatz_accel.xd --stats` | `5 × T = 10^12` (**5 trillion** logical steps: guarded counter + 46b Halting Collatz + 43b Cycling Collatz) | `blind_calls = 1 (tn=1)` per eval (`5` calls total, persistent `Pool`: `5.7x` faster than `v0.1.0`) | `59 ms` |
| Symbolic Tower `LID` Interop | `pimp symbolic-lid 49893849` | `N(2^(2^50331648))` via `LID -> Expr -> Limb::symbolic_tree` | `mod_7 = 2`, `mod_1000 = 936`, `work = 67` | `7 ms` |
| `eid-v1` 100k Normal-Form Census | `pimp census-eid 0 100000` | First `100,000` closed `eid-v1` expressions via `EvalSession` | **`100,000 / 100,000` resolved** (`99,980` NFs + `20` cycles, **`0` limits**, `~351k EIDs/s`) | `285 ms` |
| `PID -> LID` Compilation & `speed_parity` Regression Suite | `cargo test --workspace --test speed_parity` | `Pimp` vs raw `Limb` (`10k LIDs`, `3k Exprs`, `10^50` Church) vs raw `Blind` (`FastBlindPlan`) + `PID 1..=50 -> LID` | `$add` = `19` normal-form `Limb` nodes; **100% bit-exact parity `Limb == Blind`** (`>= 500` register checks) | `< 1 s` |

---

## 1. Unified Hybrid Arithmetic — 100% `FastBlindPlan` Fusion (`examples/arithmetic_hybrid.xd`)

Demonstrates embedding five Blind TIPL arithmetic `program`s (`$dup` PID `13`, `$add` PID `3065`, `$sub` PID `640`, `$mul` PID `81595`, `$divmod` PID `73240390182405748261338786279952257`) directly alongside pure higher-order Pimp `function`s (`$twice`, `$compose`, `$inc`, `$poly`, `$quot_and_rem_plus_one`) with automatic constant-init, scratch disposal, multi-output destructuring (`q, r = $divmod(n, d)`), and `.idx` projection.

In `Pimp v0.2.0`, `XdSession` pre-compiles first-order functions (`$poly`, `$quot_and_rem_plus_one`) into Tier-0B `FastBlindPlan`s and fuses Stage 1 `Limb`-erased higher-order residuals (`$twice($inc, 40)`, `$compose($inc, $sub(100), 37)`, `$add($dup(8).0, $dup(8).1)`) via Tier-1 `RegionIr` fusion, cutting **every single eval in the script down to `blind_calls = 1`** (down from 2 calls per eval in `v0.1.0`):

### Command
```powershell
.\target\release\pimp.exe run examples/arithmetic_hybrid.xd --stats
```
*(Add `--ids` to inspect all compiled `PID`, `PFID`, `PEID`, `FID`, and `EID` integers.)*

### Observed Output (`9 ms` total)
```text
eval[0] = 42  (nf=42, steps=9)
  stats: limb_steps=8 limb_nodes=21->17 blind_calls=1 (t1=1, tn=0) total_logical_steps=1 zero_shortcuts=0
eval[1] = 64  (nf=64, steps=9)
  stats: limb_steps=8 limb_nodes=33->17 blind_calls=1 (t1=1, tn=0) total_logical_steps=1 zero_shortcuts=0
eval[2] = 16  (nf=16, steps=3)
  stats: limb_steps=2 limb_nodes=21->17 blind_calls=1 (t1=1, tn=0) total_logical_steps=1 zero_shortcuts=0
eval[3] = 54  (nf=54, steps=1)
  stats: limb_steps=0 limb_nodes=0->0 blind_calls=1 (t1=1, tn=0) total_logical_steps=1 zero_shortcuts=0
eval[4] = (9, 3)
  stats: limb_steps=0 limb_nodes=0->0 blind_calls=1 (t1=1, tn=0) total_logical_steps=1 zero_shortcuts=0
eval[5] = 2  (nf=2, steps=1)
  stats: limb_steps=0 limb_nodes=0->0 blind_calls=1 (t1=1, tn=0) total_logical_steps=1 zero_shortcuts=0
```

---

## 2. Unified `loop` Control Flow, Rule B3 Early-Stop & Euclidean GCD (`examples/loops_and_gcd.xd`)

Demonstrates all four unified `loop` idioms with zero breaking changes to `peid-v1`/`pfid-v1`:
1. **Bounded `for (n)` with auto-canonical register permutation (`$fib_loop`):** User writes natural `program $fib(a, b, c)` and `a, b, c = loop(0, 1, 0) for (n) { a, b, c = $fib(a, b, c); return a, b, c }`; Pimp auto-permutes to Blind's canonical register order `(a, c, b)` and executes in **1 `Blind::Pool` call** (`$fib_loop(10) = 55`, `$fib_loop(100) = 354224848179261915075`).
2. **Conditional `for (1) while (cond)` (`$swap_if`):** Zero Curry `Y`, pure Tier-0A `EvalSession` (`blind_calls = 0`), $O(1)$ via `nat_const_lam_sound`: `$swap_if(1, 10, 20) = (20, 10)`, `$swap_if(0, 10, 20) = (10, 20)`.
3. **Bounded + guarded `for (limit) while (x)` (`$collatz_until_halt`):** Dispatches Rule **B3** (`Pool::evaluate(..., T = 10^12, Some(x))`), stopping at the exact first tick `t = 14` where `x` drops to `0` on state `(14, 0, 0, 1, 0)` in **1 single Blind call**.
4. **Unbounded `while (b)` (`$gcd`):** Computes Euclidean GCD via single-call CPS continuation destructuring `q, r = $divmod(a, b)` inside `Y`-abstracted Stage 1 `Limb` optimization (`limb_nodes = 65 -> 61`), solving `$gcd(48, 18) = 6` and `$gcd(1071, 462) = 21` in **exactly 3 Blind `$divmod` calls each**!

### Command
```powershell
.\target\release\pimp.exe run examples/loops_and_gcd.xd --stats
```

### Observed Output (`39 ms` total)
```text
eval[0] = 55  (nf=55, steps=1)
  stats: limb_steps=0 limb_nodes=0->0 blind_calls=1 (t1=0, tn=1) total_logical_steps=10 zero_shortcuts=0
eval[1] = 354224848179261915075  (nf=354224848179261915075, steps=1)
  stats: limb_steps=0 limb_nodes=0->0 blind_calls=1 (t1=0, tn=1) total_logical_steps=100 zero_shortcuts=0
eval[2] = (20, 10)
  stats: limb_steps=0 limb_nodes=0->0 blind_calls=0 (t1=0, tn=0) total_logical_steps=0 zero_shortcuts=0
eval[3] = (10, 20)
  stats: limb_steps=0 limb_nodes=0->0 blind_calls=0 (t1=0, tn=0) total_logical_steps=0 zero_shortcuts=0
eval[4] = (14, 0, 0, 1, 0)
  stats: limb_steps=0 limb_nodes=0->0 blind_calls=1 (t1=0, tn=1) total_logical_steps=14 zero_shortcuts=0
eval[5] = 6  (nf=6, steps=9)
  stats: limb_steps=6 limb_nodes=65->61 blind_calls=3 (t1=3, tn=0) total_logical_steps=3 zero_shortcuts=0
eval[6] = 21  (nf=21, steps=9)
  stats: limb_steps=6 limb_nodes=65->61 blind_calls=3 (t1=3, tn=0) total_logical_steps=3 zero_shortcuts=0
```

---

## 3. Higher-Order Combinator Erasure + Accelerated Fibonacci (`examples/higher_order_fib.xd`)

Combines a 3-register Blind D0 Fibonacci stepper (`$fib`, `W = 3`, canonical `PID = 1983725`) with pure Church combinators (`$twice`, `$mul`, `$fst3`). In `eval[2]`, `$mul(1000, 4)($twice($twice($step_of($fib))), $tuple(0, 0, 1))` passes through both stages:
1. **Stage 1 (`Limb`):** Abstracts the `PID` and `Nat` leaves (`1000`, `4`, `0`, `1`), erases `$mul` and both `$twice` closures in **13 beta steps**, shrinking the AST from **`31 -> 21` nodes** into a fused `1000 (4 (λs. s P0 P0 P0 P0))` stepper.
2. **Stage 2 (`Blind::Pool`):** Fuses `1000 * 4 * 4 = 16,000` into **one single `T = 16,000` call** (`blind_calls = 1`, `t1 = 0`, `tn = 1`), computing the exact 3,344-digit / 11,107-bit Fibonacci pair `(F_16000, 0, F_16001)`.

### Command
```powershell
.\target\release\pimp.exe run examples/higher_order_fib.xd --stats
```

### Measured Result (`6 ms` total)
- `eval[0]`: `(55, 0, 89)` — `limb_steps=0`, `blind_calls=1 (t1=0, tn=1)`, `total_logical_steps=10`
- `eval[1]`: `55` — `limb_steps=0`, `blind_calls=1 (t1=0, tn=1)`, `total_logical_steps=10`
- `eval[2]` (`T = 16,000`): `(F_16000, 0, F_16001)` where `F_16000 = 283634462237...476179458875` (3,344 digits, 11,107 bits) and `F_16001 = 458930200280...931860393501` (3,344 digits, 11,108 bits):
  - `limb_steps = 13`, `limb_nodes = 31 -> 21`
  - `blind_calls = 1 (t1=0, tn=1)`, `total_logical_steps = 16000`
  - **Wall-clock time:** `6 ms`

---

## 4. Five Trillion Logical Steps of Blind L0 Acceleration (`examples/collatz_accel.xd`)

Executes five independent `T = 10^12` queries (**`5 × 10^12` = 5 trillion logical ticks total**) through Pimp's persistent-`Pool` `XdSession` on three canonical L0 machines:
1. **`$counter`** (canonical `PID = 16669`): guarded L0 counter (open guard `g = 1` $\implies$ `acc = 10^12`; closed guard `g = 0` $\implies$ frozen at `0`).
2. **`$collatz`** (minimal 46-bit L0 Halting@1 Terras Collatz, L0 `PID = 47314606142421`, canonical `PID = 128899605504085`): starting from `n = 27`, traverses all 70 Terras steps (peak `4616`) and halts at pass `10,250` on the exact fixed point `(0, 1, 0, 0, 1)`.
3. **`$collatz_cyc`** (global-minimum 43-bit L0 cycling Terras Collatz, L0 `PID = 4472141144661`, canonical `PID = 12116959328725`): starting from `n = 27`, enters the `1 <-> 2` Terras cycle and lands at `T = 10^12` on `(1, 0, 1, 1, 0)`.

### Command
```powershell
.\target\release\pimp.exe run examples/collatz_accel.xd --stats
```

### Measured Result (`59 ms` total — `5.7x` faster than `v0.1.0`'s `338 ms`)
```text
eval[0] = (1, 1, 1000000000000, 0)
  stats: limb_steps=0 limb_nodes=0->0 blind_calls=1 (t1=0, tn=1) total_logical_steps=1000000000000 zero_shortcuts=0
eval[1] = 1000000000000  (nf=1000000000000, steps=1)
  stats: limb_steps=0 limb_nodes=0->0 blind_calls=1 (t1=0, tn=1) total_logical_steps=1000000000000 zero_shortcuts=0
eval[2] = (1, 0, 0, 0)
  stats: limb_steps=0 limb_nodes=0->0 blind_calls=1 (t1=0, tn=1) total_logical_steps=1000000000000 zero_shortcuts=0
eval[3] = (0, 1, 0, 0, 1)
  stats: limb_steps=0 limb_nodes=0->0 blind_calls=1 (t1=0, tn=1) total_logical_steps=1000000000000 zero_shortcuts=0
eval[4] = (1, 0, 1, 1, 0)
  stats: limb_steps=0 limb_nodes=0->0 blind_calls=1 (t1=0, tn=1) total_logical_steps=1000000000000 zero_shortcuts=0
```
- **Every query:** `blind_calls = 1 (t1=0, tn=1)` for `1,000,000,000,000` logical steps.
- **Total wall-clock time:** `59 ms` across all 5 trillion logical steps.

---

## 5. Symbolic Tower Interop (`symbolic-lid 49893849`)

Decodes Limb `LID(49893849)` directly into a Pimp `Expr`, translates into `Limb` via `NatToLimb::BalancedBinary`, and invokes `Limb`'s symbolic tower analyzer (`Engine::symbolic_tree`) to evaluate the hyper-exponential Church numeral $2^{2^{50331648}}$ modulo `7` and `1000` without materializing its digits.

### Command
```powershell
.\target\release\pimp.exe symbolic-lid 49893849
```

### Measured Result (`7 ms`)
```text
LID(49893849):
  is_church = true
  label     = N(2^(2^50331648))
  exact     = -
  mod_7     = 2
  mod_1000  = 936
  work      = 67
```

---

## 6. Large-Scale `eid-v1` Normal-Form Census (`census-eid 0 100000`)

Evaluates the first `100,000` closed `eid-v1` expressions (`0 .. 100000`) in parallel via `rayon` with thread-local reusable `EvalSession`s (`Limb` for `Nat`-free terms + `DagEngine` with `nat_const_lam` and `Repeat` fusion for `Nat`-bearing terms).

### Command
```powershell
.\target\release\pimp.exe census-eid 0 100000
```

### Measured `v0.2.0` Census Result (`285 ms` — `~351,000 EIDs/s`, `100.00%` resolved)
```text
census-eid [0 .. 100000):
  normal_forms       = 99980 / 100000
  cycles             = 20
  direct_nat_nf      = 40833
  church_nat_read    = 64693
  distinct_nf_eids   = 57117
  step_limits        = 0
  node_limits        = 0
  expand_limits      = 0
  max_steps_seen     = 2147483648
  top_classes:
    #1: count=19766 nf_id=0 min_id=0 fmt=λv0. v0
    #2: count=3474 nf_id=12 min_id=10 fmt=λv0. λv1. v1
    #3: count=2281 nf_id=2 min_id=2 fmt=0
    #4: count=979 nf_id=9 min_id=9 fmt=λv0. 0
    #5: count=860 nf_id=75 min_id=75 fmt=λv0. λv1. λv2. v2
```
- **100.00% resolved in `285 ms`:** `99,980` exact normal forms + `20` `O(1)` `Reentry` cycles, **`0` `step_limits`**, **`0` `node_limits`**, **`0` `expand_limits`**.

---

## 7. Canonical `PID -> LID` Compilation & `speed_parity` Regression Suite

The integration test suite `crates/pimp-eval/tests/speed_parity.rs` (run automatically by `cargo test --workspace` and `scripts/verify_all.ps1`) verifies Pimp's zero-overhead parity against raw `Limb` and raw `Blind` across three suites:

1. **Suite A — Pure Functional (`Pimp::EvalSession` vs raw `Limb::Engine`):**
   - Exact bit-for-bit parity on `LID 0..10,000` (`EvalSession::eval_lid` == raw `Limb::Engine::normalize`).
   - Exact parity on `3,000` `Nat`-free `eid-v1` expressions (`EvalSession::eval_expr_fast` == raw `Limb::Engine::normalize_tree`, matching exact step counts and normal forms).
   - Symbolic tower parity on `LID(49893849)` (`mod_7 == 2`, `mod_1000 == 936`).
   - Exact $O(1)$ symbolic Church arithmetic on $10^{50}$ `$add` and `$mul`.
2. **Suite B — Blind Home Turf (`FastBlindPlan` vs raw `Blind::Pool`):**
   - `$poly(7, 5) == 54`, `$twice($inc, 40) == 42`, `$quot_and_rem_plus_one(43, 5) == (9, 3)`, `Fib(16,000)` (`T = 16,000`, 11,107-bit `F_16000`), and `T = 10^12` counter (`PID 16669`): every workload executes in **`blind_calls == 1`** matching raw `Blind::Pool::evaluate` bit-for-bit.
   - Verifies lazy `compile_plan_to_pid` roundtrips every fused plan into a canonical Blind `PID` preserving `RegionIr::ir_hash`.
3. **Suite C — Bit-for-Bit `PID -> LID` & `PEID -> LID` Parity (`Limb == Blind`):**
   - Compiles canonical 3-register `$add` (`(0||2); (1||2)`) to **`19` normal-form `limb_codec::Node`s**.
   - Verifies **100% bit-exact parity (`Limb == Blind`)** on **`PID 1..=50`**, `PID(415)`, and canonical `$dup`, `$add`, `$sub`, `$mul`, `$fib`, `$counter` across diverse register input vectors (`>= 500` exact register checks), plus `PID -> LID -> Limb` tape roundtrips and multi-PID `PEID -> LID` end-to-end checks.

### Command
```powershell
$env:RUSTC_WRAPPER = ""
cargo test -p pimp-eval --test speed_parity --release
```
