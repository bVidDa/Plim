# End-to-End Benchmarks & Reproducible Demonstrations (`Pimp-PLIM v0.6.0`)

All demonstrations run with **zero floating-point arithmetic (`0` floats)**, **zero built-in arithmetic operators**, and exact arbitrary-precision `BigUint` / `SymNat` evaluation across the **`XdSession` 3-tier fast dispatch** (`EvalSession` + **Limb-TILC v1.1.0** `Y`-safe partial evaluation / `dag_to_nodes` / `limb-arith` / warm `TreeProver` / `golf_tree` + persistent **Blind-TIPL v3.1.0** `Pool`, `FastBlindPlan` `RegionIr` fusion & compacted nested/`if` `loop` fusion).

> **`v0.4.0–v0.4.1` Runtime, CLI/RPC & Verification Highlights:**
> - **Warm `TreeProver` + `Limb v0.9.0` helpers (`v0.4.1`):** `EvalSession` lazily keeps a warm `limb_prove::tree::TreeProver` reused across `prove_expr_if_open` and `pimp rpc prove`; `limb_bridge.rs` delegates DAG unfolding to `limb_codec::dag_to_nodes`; `prove_bridge.rs` uses `GolfResult::link_steps()`.
> - **Unified Lean `4.37.0` toolchain** (`lean-toolchain` pinned to `leanprover/lean4:v4.37.0`, matching `Blind-TIPL` and `Limb-TILC`): all `9/9` Lean modules / `71` audited theorems compile and audit in **`3.75 s`** (`0` warnings, `0` `sorryAx`, `0` custom axioms).
> - **Direct `EvalSession::eval_lid` fast path & single-pass `PID -> LID` / `FID -> LID`:** RPC `eval(lid, mode="normal")` avoids `LID <-> EID` roundtrips and directly leverages `limb-arith` affine shortcuts; `PID -> LID` and `FID -> LID` encode directly via `limb_codec::{encode, format_blc}` with zero redundant compilation.
> - **`pimp-rpc-1` ↔ `limb-rpc-1` harmonization & CLI polish:** unified `internal_error` error code, `"project": "Pimp-PLIM"` / `"repository": "Plim"` in `version`, dual budget parameter aliases (`max_steps`/`steps`, `max_nodes`/`nodes`, `max_work`/`work`), configurable `GolfConfig` (`--max-steps`/`--steps`, `--max-nodes`/`--nodes`, `--au` / `enable_au`), and consistent `--json` on `pid-to-lid` / `peid-to-lid` both with and without `--golf`.
> - All end-to-end runtime benchmark measurements below are carried forward intact from the `v0.3.0` baseline (zero codec or evaluator regressions).

Build the optimized CLI once from the repository root:

```powershell
$env:RUSTC_WRAPPER = ""
cargo build --release -p pimp-cli
```

---

## Summary Table (`Pimp-PLIM v0.6.0`)

| Demonstration | Command | Key Workload | Key Measured Result | Wall Time |
|---|---|---|---|---:|
| Hybrid Blind + Pimp Arithmetic (`FastBlindPlan` Fusion) | `pimp run examples/arithmetic_hybrid.xd --stats` | 5 Blind TIPL programs (`$dup`, `$add`, `$sub`, `$mul`, `$divmod`) + higher-order combinators | **All 6 evals `fused=true, blind_calls=1 (t1=1, tn=0)`** (`42`, `64`, `16`, `54`, `(9, 3)`, `2`) | `11.1 ms` |
| Unified `loop`, Multi-Call Loop Fusion & Euclidean GCD | `pimp run examples/loops_and_gcd.xd --stats` | `$fib_loop`, multi-call `$fib_add_loop(100)`, `$swap_if`, Rule B3 Collatz, unbounded `while` `$gcd` | **`2.5×` faster than `v0.2.0` (`39 ms`)**: `$fib_add_loop(100)` & `$gcd` **fused to `blind_calls=1 (tn=1)`**, exact `total_logical_steps=14` on Collatz | `15.8 ms` |
| Higher-Order Fibonacci Acceleration | `pimp run examples/higher_order_fib.xd --stats` | `T = 16,000` via `$mul(1000, 4)($twice($twice($step_of($fib))), ...)` | `blind_calls = 1 (tn=1)`, exact 3,344-digit `F_16000` | `10.1 ms` |
| Trillion-Step Collatz & Counter Acceleration | `pimp run examples/collatz_accel.xd --stats` | `5 × T = 10^12` (**5 trillion** logical steps: guarded counter + 46b Halting Collatz + 43b Cycling Collatz) | `blind_calls = 1 (tn=1)` per eval (`5` calls total on persistent `Pool`) | `46.6 ms` |
| Symbolic Tower `LID` Interop | `pimp symbolic-lid 49893849` | `N(2^(2^50331648))` via `LID -> Expr -> Limb::symbolic_tree` | `size_rank = >2^(2^50331648)`, `mod_7 = 2`, `mod_1000 = 936`, `work = 67` | `9.4 ms` |
| `eid-v1` 100k Normal-Form Census (94 Affine Rules) | `pimp census-eid 0 100000` | First `100,000` closed `eid-v1` expressions (`70.27%` affine hit rate) | **`100.00%` resolved** (`99,980` NFs + `20` cycles, **`0` limits**, `distinct_nf_eids = 57,103`, **`~605k EIDs/s`**, `1.72×` faster than `v0.2.0`) | `165.3 ms` |
| `eid-v1` **1 Million** Normal-Form Census | `pimp census-eid 0 1000000` | First **1,000,000** closed `eid-v1` expressions via `affine.rs` + `ChunkAcc` + `EvalSession` | **`99.9936%` resolved** (`999,699` NFs + `237` cycles + `64` step limits, `0` node/expand limits, **`~486k EIDs/s`**) | `2.06 s` |
| Unified Formal Prover (`Limb` & `Blind` Lean 4 Certs) | `pimp prove lid 441` / `pimp prove pid 16669 1,1,0,0 1` | $\Omega$ (`LID 441`) via `BlcVerify.lean` + guarded counter (`PID 16669`) via Lean 4 `never_zero` | `NonTerminating` (`table(curated)` + full `BlcVerify.lean` payload; `blind_never(no_consumer)` + standalone Lean 4 `theorem never_zero`) | — |
| `PID -> LID`, `--golf` & 4-Suite `speed_parity` | `cargo test -p pimp-eval --test speed_parity --release` | Suites A–D: `Limb`, `Blind`, `PID 1..=50 -> LID`, and pre/post-`--golf` parity on `$add` & `PID 19` | `$add` = `19` normal-form `Limb` nodes; **100% bit-exact parity `Limb == Blind`** before & after `--golf` | `< 1 s` |
| Formal Proof Suite (Lean `4.37.0`) | `.\scripts\verify_lean.ps1` | `9/9` Lean `4.37.0` modules (`71` audited theorems, `leanprover/lean4:v4.37.0`) | **`0` warnings, `0` `sorryAx`, `0` custom axioms** | `3.75 s` |

---

## 1. Unified Hybrid Arithmetic — 100% `FastBlindPlan` Fusion (`examples/arithmetic_hybrid.xd`)

Demonstrates embedding five Blind TIPL arithmetic `program`s (`$dup` PID `13`, `$add` PID `3065`, `$sub` PID `640`, `$mul` PID `81595`, `$divmod` PID `73240390182405748261338786279952257`) directly alongside pure higher-order Pimp `function`s (`$twice`, `$compose`, `$inc`, `$poly`, `$quot_and_rem_plus_one`) with automatic constant-init, scratch disposal, multi-output destructuring (`q, r = $divmod(n, d)`), and `.idx` projection.

`XdSession` pre-compiles first-order functions (`$poly`, `$quot_and_rem_plus_one`) into Tier-0B `FastBlindPlan`s and fuses Stage 1 `Limb`-erased higher-order residuals (`$twice($inc, 40)`, `$compose($inc, $sub(100), 37)`, `$add($dup(8).0, $dup(8).1)`) via Tier-1 `RegionIr` fusion, cutting **every single eval in the script down to `fused=true, blind_calls=1 (t1=1, tn=0)`**:

### Command
```powershell
.\target\release\pimp.exe run examples/arithmetic_hybrid.xd --stats
```
*(Add `--ids` to inspect all compiled `PID`, `PFID`, `PEID`, `FID`, and `EID` integers.)*

### Observed Result (`11.1 ms` total)
- `eval[0] = 42` (`fused=true`, `blind_calls=1 (t1=1, tn=0)`, `total_logical_steps=1`)
- `eval[1] = 64` (`fused=true`, `blind_calls=1 (t1=1, tn=0)`, `total_logical_steps=1`)
- `eval[2] = 16` (`fused=true`, `blind_calls=1 (t1=1, tn=0)`, `total_logical_steps=1`)
- `eval[3] = 54` (`fused=true`, `blind_calls=1 (t1=1, tn=0)`, `total_logical_steps=1`)
- `eval[4] = (9, 3)` (`fused=true`, `blind_calls=1 (t1=1, tn=0)`, `total_logical_steps=1`)
- `eval[5] = 2` (`fused=true`, `blind_calls=1 (t1=1, tn=0)`, `total_logical_steps=1`)

---

## 2. Unified `loop`, Multi-Call Loop Fusion & Euclidean GCD (`examples/loops_and_gcd.xd`)

Demonstrates all unified `loop` idioms — upgraded in `Pimp v0.3.0` with **multi-call `loop` body fusion (`loop_fuse.rs`)** and **`stop_var` / `StepSpec::Unbounded` on `FastBlindPlan`**, running in **`15.8 ms` total** (**`2.5×` faster** than `v0.2.0`'s `39 ms`):

1. **Bounded `for (n)` with auto-canonical register permutation (`$fib_loop`):**
   `$fib_loop(10) = 55`, `$fib_loop(100) = 354224848179261915075` — **`fused=true`, `blind_calls=1 (tn=1)`**.
2. **NEW Multi-call `for (n)` body fusion (`$fib_add_loop`):**
   `a, b = loop(0, 1) for (n) { s = $add(a, b); return b, s }` compiles via the 4-phase invariant-preserving scratch-draining epilogue into ONE fused step `RegionIr`:
   `$fib_add_loop(100) = 354224848179261915075` — **`fused=true`, `blind_calls=1 (tn=1)`, `total_logical_steps=100`**!
3. **Conditional `for (1) while (cond)` (`$swap_if`):**
   Pure functional Tier-0A (`blind_calls=0`, $O(1)$ via `nat_const_lam_sound`): `$swap_if(1, 10, 20) = (20, 10)`, `$swap_if(0, 10, 20) = (10, 20)`.
4. **Bounded + guarded `for (limit) while (x)` (`$collatz_until_halt`):**
   `$collatz_until_halt(27, 10^12) = (14, 0, 0, 1, 0)` — **`fused=true`, `blind_calls=1 (tn=1)`, `total_logical_steps=14`** (exact early-stop step accounting via `res.steps.to_biguint()`).
5. **Unbounded `while (b)` Euclidean GCD (`$gcd`):**
   Multi-call CPS destructuring `q, r = $divmod(a, b); return b, r` inside unbounded `while (b)` now fuses into a single `FastBlindPlan` with `stop_var = Some(b)` and `StepSpec::Unbounded`:
   `$gcd(48, 18) = 6` and `$gcd(1071, 462) = 21` — **NOW `fused=true`, `blind_calls=1 (tn=1)`, `total_logical_steps=3`** (down from 3 separate Blind calls in `v0.2.0`!).

### Command
```powershell
.\target\release\pimp.exe run examples/loops_and_gcd.xd --stats
```

### Measured Summary (`15.8 ms` total)

| Eval | Expression | Value | `fused` | `blind_calls` | `total_logical_steps` |
|---:|---|---|---|---:|---:|
| `0` | `$fib_loop(10)` | `55` | `true` | `1 (tn=1)` | `10` |
| `1` | `$fib_loop(100)` | `354224848179261915075` | `true` | `1 (tn=1)` | `100` |
| `2` | `$fib_add_loop(100)` | `354224848179261915075` | `true` | `1 (tn=1)` | `100` |
| `3` | `$swap_if(1, 10, 20)` | `(20, 10)` | `false` (Tier 0A) | `0` | `0` |
| `4` | `$swap_if(0, 10, 20)` | `(10, 20)` | `false` (Tier 0A) | `0` | `0` |
| `5` | `$collatz_until_halt(27, 10^12)` | `(14, 0, 0, 1, 0)` | `true` | `1 (tn=1)` | `14` |
| `6` | `$gcd(48, 18)` | `6` | `true` | `1 (tn=1)` | `3` |
| `7` | `$gcd(1071, 462)` | `21` | `true` | `1 (tn=1)` | `3` |

---

## 3. Higher-Order Combinator Erasure + Accelerated Fibonacci (`examples/higher_order_fib.xd`)

Combines a 3-register Blind D0 Fibonacci stepper (`$fib`, `W = 3`, canonical `PID = 1983725`) with pure Church combinators (`$twice`, `$mul`, `$fst3`). In `eval[2]`, `$mul(1000, 4)($twice($twice($step_of($fib))), $tuple(0, 0, 1))` passes through both stages:
1. **Stage 1 (`Limb`):** Abstracts the `PID` and `Nat` leaves (`1000`, `4`, `0`, `1`), erases `$mul` and both `$twice` closures, and shrinks the AST into a fused stepper.
2. **Stage 2 (`Blind::Pool`):** Fuses `1000 * 4 * 4 = 16,000` into **one single `T = 16,000` call** (`blind_calls = 1`, `tn = 1`), computing the exact 3,344-digit / 11,107-bit Fibonacci pair `(F_16000, 0, F_16001)`.

### Command
```powershell
.\target\release\pimp.exe run examples/higher_order_fib.xd --stats
```

### Measured Result (`10.1 ms` total)
- `eval[0]`: `(55, 0, 89)` — `blind_calls = 1 (tn=1)`, `total_logical_steps = 10`
- `eval[1]`: `55` — `blind_calls = 1 (tn=1)`, `total_logical_steps = 10`
- `eval[2]` (`T = 16,000`): exact 3,344-digit `F_16000 = 283634462237...476179458875`, `blind_calls = 1 (tn=1)`, `total_logical_steps = 16000`
- **Wall-clock time:** `10.1 ms`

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

### Measured Result (`46.6 ms` total)
- `eval[0] = (1, 1, 1000000000000, 0)` — `blind_calls = 1 (tn=1)`, `total_logical_steps = 1000000000000`
- `eval[1] = 1000000000000` — `blind_calls = 1 (tn=1)`, `total_logical_steps = 1000000000000`
- `eval[2] = (1, 0, 0, 0)` — `blind_calls = 1 (tn=1)`, `total_logical_steps = 1000000000000`
- `eval[3] = (0, 1, 0, 0, 1)` — `blind_calls = 1 (tn=1)`, `total_logical_steps = 1000000000000`
- `eval[4] = (1, 0, 1, 1, 0)` — `blind_calls = 1 (tn=1)`, `total_logical_steps = 1000000000000`
- **Total wall-clock time:** `46.6 ms` across all 5 trillion logical steps.

---

## 5. Symbolic Tower Interop (`symbolic-lid 49893849`)

Decodes Limb `LID(49893849)` directly into a Pimp `Expr`, translates into `Limb` via `NatToLimb::BalancedBinary`, and invokes `Limb`'s symbolic tower analyzer (`Engine::symbolic_tree`) to evaluate the hyper-exponential Church numeral $2^{2^{50331648}}$ modulo `7` and `1000` without materializing its digits. In `Pimp v0.3.0`, `SymbolicTowerResult` adds `size_rank` and uses `Option<u64>` for `mod_7` / `mod_1000` (rendering `-` in CLI / `null` in JSON when unavailable).

### Command
```powershell
.\target\release\pimp.exe symbolic-lid 49893849
```

### Measured Result (`9.4 ms`)
```text
LID(49893849):
  is_church = true
  label     = N(2^(2^50331648))
  size_rank = >2^(2^50331648)
  exact     = -
  mod_7     = 2
  mod_1000  = 936
  work      = 67
```

---

## 6. Large-Scale `eid-v1` Normal-Form Census — 100k & 1 Million EIDs

In `Pimp v0.3.0`, the parallel `rayon` census combines **94 pure-$\beta$ (zero-$\eta$) affine progression rules** (`crates/pimp-eval/src/affine.rs`: 86 `OnceLock` mod-216 bucketed table rules + 8 inline `Nat` / `λ^{1..=7}. Nat` lanes + 28 `λ^{1..=7}. Var` leaves), a **zero-allocation `u64` `ChunkAcc`**, and an **`8,192`-node `DagEngine::to_expr` cap**, backed by thread-local reusable `EvalSession`s.

### 6.1 100k Census (`census-eid 0 100000`) — `165.3 ms` (`~605k EIDs/s`, `1.72×` faster than `v0.2.0`'s `285 ms`)
```powershell
.\target\release\pimp.exe census-eid 0 100000
```
- **Affine hit rate:** `70.27%` on `0..100,000` (`68.93%` resolved with zero AST decode and zero evaluation; all 94 rules exhaustively verified bit-for-bit on `0..20,000` against both `eval_eid` and `DagEngine`).
- **Resolution:** **`100.00%` resolved** (`99,980` normal forms + `20` cycles, **`0` `step_limits`**, **`0` `node_limits`**, **`0` `expand_limits`**), `distinct_nf_eids = 57,103`.

### 6.2 1 Million Census (`census-eid 0 1000000`) — `2.06 s` (`~486k EIDs/s`, `99.9936%` resolved)
```powershell
.\target\release\pimp.exe census-eid 0 1000000
```

```text
census-eid [0 .. 1000000):
  normal_forms       = 999699 / 1000000
  cycles             = 237
  direct_nat_nf      = 414788
  church_nat_read    = 638001
  distinct_nf_eids   = 571260
  step_limits        = 64
  node_limits        = 0
  expand_limits      = 0
  top_classes:
    #1: count=183530 nf_id=0  fmt=λv0. v0
    #2: count=34309  nf_id=12
    #3: count=22974  nf_id=2
    #4: count=9811   nf_id=9
    #5: count=8511   nf_id=75
```

---

## 7. Unified Formal Prover (`pimp prove`)

`crates/pimp-eval/src/prove_bridge.rs` connects both formal proof engines under one CLI and RPC surface (`pimp prove` / RPC `prove`), cleanly separating uncertified runtime `EvalStatus::Cycle` from Lean-certified `EvalStatus::NonTerminating`:

### Commands
```powershell
# Prove Omega (LID 441) divergence via Limb BlcVerify.lean (14 tags, BIx, BT2, EagerSmartDemand):
.\target\release\pimp.exe prove lid 441

# Prove Blind counter (PID 16669) guard register x1 never reaches 0 via Blind Pool + Lean 4 export (19 ProofAxiom variants):
.\target\release\pimp.exe prove pid 16669 1,1,0,0 1
```

### Live Measured Results
- **`pimp prove lid 441` ($\Omega$):**
  - `verdict = NonTerminating`, `backend = limb_prove_tree`, `cert_tag = table(curated)`
  - Emits full `BlcVerify.lean` certificate payload (`T 1 0 1 ... / B 010001101000011010 0 0`).
- **`pimp prove pid 16669 1,1,0,0 1` (guarded counter with open guard `x1 = 1`):**
  - `verdict = NonTerminating`, `backend = blind_pool`, `cert_tag = blind_never(no_consumer)`
  - Emits complete standalone Lean 4 theorem: `theorem never_zero (t : Nat) : (runSteps t initState).x1 > 0`.

---

## 8. Canonical `PID -> LID`, Certified `--golf` & 4-Suite `speed_parity` Regression Suite

The integration test suite `crates/pimp-eval/tests/speed_parity.rs` (run automatically by `cargo test --workspace` and `scripts/verify_all.ps1`) verifies Pimp's zero-overhead parity against raw `Limb` and raw `Blind` across **four** suites:

1. **Suite A — Pure Functional (`Pimp::EvalSession` vs raw `Limb::Engine`):**
   - Exact bit-for-bit parity on `LID 0..10,000` (`EvalSession::eval_lid` == raw `Limb::Engine::normalize`).
   - Exact parity on `3,000` `Nat`-free `eid-v1` expressions (`EvalSession::eval_expr_fast` == raw `Limb::Engine::normalize_tree`, matching exact step counts and normal forms).
   - Symbolic tower parity on `LID(49893849)` (`mod_7 == Some(2)`, `mod_1000 == Some(936)`, `size_rank == ">2^(2^50331648)"`).
   - Exact $O(1)$ symbolic Church arithmetic on $10^{50}$ `$add` and `$mul`.
2. **Suite B — Blind Home Turf (`FastBlindPlan` vs raw `Blind::Pool`):**
   - `$poly(7, 5) == 54`, `$twice($inc, 40) == 42`, `$quot_and_rem_plus_one(43, 5) == (9, 3)`, `Fib(16,000)` (`T = 16,000`, 11,107-bit `F_16000`), and `T = 10^12` counter (`PID 16669`): every workload executes in **`blind_calls == 1`** matching raw `Blind::Pool::evaluate` bit-for-bit.
   - Verifies lazy `compile_plan_to_pid` roundtrips every fused plan into a canonical Blind `PID` preserving `RegionIr::ir_hash`.
3. **Suite C — Bit-for-Bit `PID -> LID` & `PEID -> LID` Parity (`Limb == Blind`):**
   - Compiles canonical 3-register `$add` (`(0||2); (1||2)`) to **`19` normal-form `limb_codec::Node`s**.
   - Verifies **100% bit-exact parity (`Limb == Blind`)** on **`PID 1..=50`**, `PID(415)`, and canonical `$dup`, `$add`, `$sub`, `$mul`, `$fib`, `$counter` across diverse register input vectors (`>= 500` exact register checks), plus `PID -> LID -> Limb` tape roundtrips and multi-PID `PEID -> LID` end-to-end checks.
4. **Suite D — Certified Pure-$\beta$ `--golf` Semantic Parity (`Limb == Blind` before & after `--golf`):**
   - Runs `golf_pid` (`Limb::golf_tree` + `Links.lean`, pure-$\beta$ only, zero $\eta$) on `$add` and `PID 19`, verifying bit-for-bit `Limb == Blind` semantic parity before and after compression.

### Command
```powershell
$env:RUSTC_WRAPPER = ""
cargo test -p pimp-eval --test speed_parity --release
```
