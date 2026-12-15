# End-to-End Benchmarks & Reproducible Demonstrations (`Pimp v0.1.0`)

All demonstrations run with **zero floating-point arithmetic (`0` floats)**, **zero built-in arithmetic operators**, and exact arbitrary-precision `BigUint` / `SymNat` evaluation across the dual `Limb v0.7.0` + `Blind v2.7.0` pipeline.

Build the optimized CLI once from the repository root:

```powershell
$env:RUSTC_WRAPPER = ""
cargo build --release -p pimp-cli
```

---

## Summary Table

| Demonstration | Command | Key Workload | Key Measured Result | Wall Time |
|---|---|---|---|---:|
| Hybrid Blind + Pimp Arithmetic | `pimp run examples/arithmetic_hybrid.xd --stats` | 5 Blind TIPL programs (`$dup`, `$add`, `$sub`, `$mul`, `$divmod`) + higher-order Pimp combinators | 6 exact evals (`42`, `64`, `16`, `54`, `(9, 3)`, `2`); Limb erases combinators (`21->17`, `33->17`, `35->19` nodes) | `< 10 ms` |
| Higher-Order Fibonacci Acceleration | `pimp run examples/higher_order_fib.xd --stats` | `T = 16,000` via `$mul(1000, 4)($twice($twice($step_of($fib))), ...)` | `limb_steps = 13`, `limb_nodes = 31 -> 21`, `blind_calls = 1 (tn=1)`, exact 3,344-digit `F_16000` | `9 ms` |
| Trillion-Step Collatz & Counter Acceleration | `pimp run examples/collatz_accel.xd --stats` | `5 × T = 10^12` (**5 trillion** logical steps: guarded counter + 46b Halting Collatz + 43b Cycling Collatz) | `blind_calls = 1 (tn=1)` per eval (`5` calls total) | `338 ms` |
| Symbolic Tower `LID` Interop | `pimp symbolic-lid 49893849` | `N(2^(2^50331648))` via `LID -> Expr -> Limb::symbolic_tree` | `mod_7 = 2`, `mod_1000 = 936`, `work = 67` | `7 ms` |
| `eid-v1` 100k Normal-Form Census | `pimp census-eid 0 100000` | First `100,000` closed `eid-v1` expressions | Exact normal-form / cycle / Church-Nat census | *Pending post-DAG final gate* |

---

## 1. Unified Hybrid Arithmetic (`examples/arithmetic_hybrid.xd`)

Demonstrates embedding five Blind TIPL arithmetic `program`s (`$dup` PID `13`, `$add` PID `3065`, `$sub` PID `640`, `$mul` PID `81595`, `$divmod` PID `73240390182405748261338786279952257`) directly alongside pure higher-order Pimp `function`s (`$twice`, `$compose`, `$inc`, `$poly`, `$quot_and_rem_plus_one`) with automatic constant-init, scratch disposal, multi-output destructuring (`q, r = $divmod(n, d)`), and `.idx` projection.

### Command
```powershell
.\target\release\pimp.exe run examples/arithmetic_hybrid.xd --stats
```
*(Add `--ids` to inspect all compiled `PID`, `PFID`, `PEID`, `FID`, and `EID` integers.)*

### Observed Output
```text
eval[0] = 42  (nf=42, steps=10)
  stats: limb_steps=8 limb_nodes=21->17 blind_calls=2 (t1=2, tn=0) total_logical_steps=2 zero_shortcuts=0
eval[1] = 64  (nf=64, steps=10)
  stats: limb_steps=8 limb_nodes=33->17 blind_calls=2 (t1=2, tn=0) total_logical_steps=2 zero_shortcuts=0
eval[2] = 16  (nf=16, steps=4)
  stats: limb_steps=2 limb_nodes=21->17 blind_calls=2 (t1=2, tn=0) total_logical_steps=2 zero_shortcuts=0
eval[3] = 54  (nf=54, steps=10)
  stats: limb_steps=8 limb_nodes=35->19 blind_calls=2 (t1=2, tn=0) total_logical_steps=2 zero_shortcuts=0
eval[4] = (9, 3)
  stats: limb_steps=0 limb_nodes=2->2 blind_calls=2 (t1=2, tn=0) total_logical_steps=2 zero_shortcuts=0
eval[5] = 2  (nf=2, steps=1)
  stats: limb_steps=0 limb_nodes=27->27 blind_calls=1 (t1=1, tn=0) total_logical_steps=1 zero_shortcuts=0
```

---

## 2. Higher-Order Combinator Erasure + Accelerated Fibonacci (`examples/higher_order_fib.xd`)

Combines a 3-register Blind D0 Fibonacci stepper (`$fib`, `W = 3`, canonical `PID = 1983725`) with pure Church combinators (`$twice`, `$mul`, `$fst3`). In `eval[2]`, `$mul(1000, 4)($twice($twice($step_of($fib))), $tuple(0, 0, 1))` passes through both stages:
1. **Stage 1 (`Limb`):** Abstracts the `PID` and `Nat` leaves (`1000`, `4`, `0`, `1`), erases `$mul` and both `$twice` closures in **13 beta steps**, shrinking the AST from **`31 -> 21` nodes** into a fused `1000 (4 (λs. s P0 P0 P0 P0))` stepper.
2. **Stage 2 (`Blind::Pool`):** Fuses `1000 * 4 * 4 = 16,000` into **one single `T = 16,000` call** (`blind_calls = 1`, `t1 = 0`, `tn = 1`), computing the exact 3,344-digit / 11,107-bit Fibonacci pair `(F_16000, 0, F_16001)`.

### Command
```powershell
.\target\release\pimp.exe run examples/higher_order_fib.xd --stats
```

### Measured Result (`9 ms` total)
- `eval[0]`: `(55, 0, 89)` — `limb_steps=0`, `blind_calls=1 (t1=0, tn=1)`, `total_logical_steps=10`
- `eval[1]`: `55` — `limb_steps=0`, `blind_calls=1 (t1=0, tn=1)`, `total_logical_steps=10`
- `eval[2]` (`T = 16,000`): `(F_16000, 0, F_16001)` where `F_16000 = 283634462237...476179458875` (3,344 digits, 11,107 bits) and `F_16001 = 458930200280...931860393501` (3,344 digits, 11,108 bits):
  - `limb_steps = 13`
  - `limb_nodes = 31 -> 21`
  - `blind_calls = 1 (t1=0, tn=1)`
  - `total_logical_steps = 16000`
  - **Wall-clock time:** `9 ms`

---

## 3. Five Trillion Logical Steps of Blind L0 Acceleration (`examples/collatz_accel.xd`)

Executes five independent `T = 10^12` queries (**`5 × 10^12` = 5 trillion logical ticks total**) through Pimp's CPS `$step_of` + `$tuple` bridge on three canonical L0 machines:
1. **`$counter`** (canonical `PID = 16669`): guarded L0 counter (open guard `g = 1` $\implies$ `acc = 10^12`; closed guard `g = 0` $\implies$ frozen at `0`).
2. **`$collatz`** (minimal 46-bit L0 Halting@1 Terras Collatz, L0 `PID = 47314606142421`, canonical `PID = 128899605504085`): starting from `n = 27`, traverses all 70 Terras steps (peak `4616`) and halts at pass `10,250` on the exact fixed point `(0, 1, 0, 0, 1)`.
3. **`$collatz_cyc`** (global-minimum 43-bit L0 cycling Terras Collatz, L0 `PID = 4472141144661`, canonical `PID = 12116959328725`): starting from `n = 27`, enters the `1 <-> 2` Terras cycle and lands at `T = 10^12` on `(1, 0, 1, 1, 0)`.

### Command
```powershell
.\target\release\pimp.exe run examples/collatz_accel.xd --stats
```

### Measured Result (`338 ms` total)
```text
eval[0] = (1, 1, 1000000000000, 0)
  stats: limb_steps=0 limb_nodes=15->15 blind_calls=1 (t1=0, tn=1) total_logical_steps=1000000000000 zero_shortcuts=0
eval[1] = 1000000000000  (nf=1000000000000, steps=1)
  stats: limb_steps=0 limb_nodes=17->17 blind_calls=1 (t1=0, tn=1) total_logical_steps=1000000000000 zero_shortcuts=0
eval[2] = (1, 0, 0, 0)
  stats: limb_steps=0 limb_nodes=15->15 blind_calls=1 (t1=0, tn=1) total_logical_steps=1000000000000 zero_shortcuts=0
eval[3] = (0, 1, 0, 0, 1)
  stats: limb_steps=0 limb_nodes=17->17 blind_calls=1 (t1=0, tn=1) total_logical_steps=1000000000000 zero_shortcuts=0
eval[4] = (1, 0, 1, 1, 0)
  stats: limb_steps=0 limb_nodes=17->17 blind_calls=1 (t1=0, tn=1) total_logical_steps=1000000000000 zero_shortcuts=0
```
- **Every query:** `blind_calls = 1 (t1=0, tn=1)` for `1,000,000,000,000` logical steps.
- **Total wall-clock time:** `338 ms` across all 5 trillion logical steps.

---

## 4. Symbolic Tower Interop (`symbolic-lid 49893849`)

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

## 5. Large-Scale `eid-v1` Normal-Form Census (`census-eid 0 100000`)

Evaluates the first `100,000` closed `eid-v1` expressions (`0 .. 100000`) in parallel via `rayon`, classifying normal forms, cycles, direct `Nat` normal forms, Church-`Nat`-readable terms, distinct normal-form `EID` equivalence classes, and top equivalence classes.

### Command
```powershell
.\target\release\pimp.exe census-eid 0 100000
```

### Measured Post-DAG Census Result (`385 ms` — `~260,000 EIDs/s`, `19.7x` faster than tree-cloning baseline)
```text
census-eid [0 .. 100000):
  normal_forms       = 99978 / 100000
  cycles             = 20
  direct_nat_nf      = 40831
  church_nat_read    = 64691
  distinct_nf_eids   = 57117
  step_limits        = 2
  node_limits        = 0
  expand_limits      = 0
  max_steps_seen     = 2147483648
  top_classes:
    #1: count=19766 nf_id=0 min_id=0 fmt=λv0. v0
```
- **Resolved in `385 ms`:** `99,998 / 100,000` classified (`99,978` exact normal forms + `20` `O(1)` `Reentry` cycles), `0` `expand_limits`, `0` `node_limits`, only `2` work-limit terms remaining.
