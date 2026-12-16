# Pimp-PLIM (`v0.4.1`)

**Pimp-PLIM** (GitHub / local repository: **`Plim`**, PyPI / `pip`: **`Pimp-PLIM`**) is a canonical functional language and dual-engine runtime bridging **Limb-TILC** (`WorldEnd/Limb`, `v0.9.0` — pure-$\beta$ $\lambda$-calculus, `LID`, warm `TreeProver`, `limb-arith`, `dag_to_nodes`, `GolfResult::link_steps`) and **Blind-TIPL** (`WorldEnd/Blind`, `v2.9.1` — canonical TIPL counter machines, `PID`, `blind-core`) under strict soundness invariants:

- **Zero floating-point arithmetic (`0` floats)** across all Rust crates, JSON/RPC surfaces, Python oracle, and formal proofs.
- **Zero built-in arithmetic operators** — arithmetic lives purely in Church $\lambda$-functions or embedded Blind TIPL `program`s.
- **Pure-$\beta$ semantics (zero $\eta$) & Sacred Invariant #5:** `EvalStatus::Cycle` (uncertified cycle detected by `EvalSession::eval_expr_fast`) is cleanly distinct from Lean-certified `EvalStatus::NonTerminating` (promoted only by formal proof via `EvalSession::prove_expr_if_open`, `limb_prove::tree::prove_tree`, or Blind's `Pool::first_zero_until`).
- **Four exact, gapless, duplicate-free bijections over $\mathbb{N}$ (frozen `v0.1.0`, zero breaking changes since `v0.1.0`):**
  - `eid-v1`: $\mathbb{N} \leftrightarrow \mathsf{Expr}$ (pure-$\beta$ $\lambda$-expressions + native Church `Nat`)
  - `fid-v1`: $\mathbb{N} \leftrightarrow \mathsf{Func}$ (`k` parameters, `s` sequential assignments, `m >= 1` outputs)
  - `peid-v1`: $\mathbb{N} \leftrightarrow (\vec{P},\, \mathsf{Expr}(|\vec{P}|))$ (bridged expressions with delta-gap sorted Blind `PID` tables)
  - `pfid-v1`: $\mathbb{N} \leftrightarrow (\vec{P},\, \mathsf{Func}(|\vec{P}|))$ (bridged functions with delta-gap sorted Blind `PID` tables)
- **Unified `loop` control flow, Multi-Call Loop Fusion & `XdSession` 3-tier fast dispatch:**
  - Single `loop(e0, ...) [for (n)] [while (c)] { ... return ... }` construct covering bounded `for`, guarded `for..while`, conditional `if` (`for (1) while (cond)`), and unbounded `while` with auto-canonical Blind register permutation.
  - Multi-call `loop` body fusion (`loop_fuse.rs`) + `stop_var` & `StepSpec::Unbounded` on `FastBlindPlan`: fuses **any** first-order `loop` body (including multi-call Blind pipelines like `$fib_add_loop`, CPS tuple destructuring like Euclidean `$gcd` via `$divmod`, outer invariant `Param`s, and body `Nat` constants) into **1 `Blind::Pool` call** via a 4-phase invariant-preserving scratch-draining epilogue, with exact early-stop step accounting (`res.steps.to_biguint()`).
- **Unified Formal Prover, Certified Pure-$\beta$ `--golf` Compression & 94-Rule Affine Census:**
  - `pimp prove` CLI & 8th RPC method `prove` unify `limb_prove::tree::prove_tree` (`BlcVerify.lean` 14 tags, `BIx`, `BT2`, `EagerSmartDemand`) and `blind_core::Pool::first_zero_until` + `prove_never_region_certificate` / Lean 4 region theorem export (19 `ProofAxiom` variants).
  - Pure-$\beta$ `--golf` compression (`Limb::golf_tree` + `Links.lean`, zero $\eta$) on `pid-to-lid`, `peid-to-lid`, and RPC `compile_pid` with configurable `GolfConfig` (`--metric nodes|blc|lid|rank`, `--max-steps`/`--steps`, `--max-nodes`/`--nodes`, `--au` / `enable_au`).
  - 94 pure-$\beta$ affine progression census rules (`affine.rs`) + zero-alloc `u64` `ChunkAcc` achieve `70.27%` hit rate on `0..100,000` (`165.3 ms`, `~605k EIDs/s`) and evaluate **1,000,000 EIDs in `2.06 s`** (`~486k EIDs/s`, `99.9936%` resolved).
- **Canonical cross-engine compilation & stateful NDJSON RPC (`pimp-rpc-1` harmonized with `limb-rpc-1`):**
  - Single-pass pure-$\beta$ Church CPS compiler (`PID / PEID / FID / PFID -> LID`) via direct `limb_codec::{encode, format_blc}` (zero redundant compilation or `EID` roundtrips), covering all 18 ordinary + 4 `CALL` TIPL shapes (`$add` = 19 normal-form `Limb` nodes; 100% bit-exact parity `Limb == Blind` before and after `--golf`), plus lazy `.xd -> PID` fusion (`compile-pid`).
  - Persistent `pimp rpc` server (`pimp-rpc-1`, **8 methods**, zero floats, base-10 string `BigUint`s) harmonized with `limb-rpc-1`: unified `internal_error` error code, `"project": "Pimp-PLIM"` / `"repository": "Plim"` in `version`, dual budget parameter aliases (`max_steps`/`steps`, `max_nodes`/`nodes`, `max_work`/`work`), direct `EvalSession::eval_lid` fast path on `eval(lid, mode="normal")` (zero `LID <-> EID` roundtrip, directly leveraging `limb-arith` affine shortcuts), configurable `GolfConfig`, and consistent `--json` output on `pid-to-lid` and `peid-to-lid` both with and without `--golf`.
- **`wasm32`-clean core crates:** `pimp-codec`, `pimp-eval`, and `pimp-xd` (synced with `wasm32`-clean `Limb-TILC v0.9.0` and `Blind-TIPL v2.9.1`) compile cleanly to `wasm32-unknown-unknown`.

---

## Documentation

- [docs/FORMAT.md](docs/FORMAT.md) — Bijection specifications (`gamma`, `eid-v1`, `fid-v1`, `peid-v1`, `pfid-v1`), `EID <-> LID` interop, single-pass canonical `PID / PEID / FID / PFID -> LID` compilation & `--golf` compression, golden vectors, and 9-module / 71-theorem Lean `4.37.0` summary.
- [docs/SEMANTICS.md](docs/SEMANTICS.md) — Pure-$\beta$ + Church `Nat` + $O(1)$ constant-lambda rule + `SymNat` + `Repeat` fusion + 94-rule affine progression fast path, unified `loop` construct & multi-call `loop` body fusion, Blind `PID` Rules B1–B4, unified prover (`prove_bridge.rs`), and `XdSession` 3-tier fast dispatch.
- [docs/BRIDGE_CONTRACT.md](docs/BRIDGE_CONTRACT.md) — Full `pimp-rpc-1` NDJSON protocol specification harmonized with `limb-rpc-1` (`pimp rpc`, all **8 methods** including `prove` and `compile_pid` `--golf`, unified `internal_error`, dual budget aliases, `GolfConfig`, `prove(pid)` Lean-cert note, exact integer & nullable wire rules, `MAX_JSON_DEPTH = 64`, and CLI `--json` flags).
- [docs/BENCHMARKS.md](docs/BENCHMARKS.md) — Reproducible `Pimp-PLIM v0.4.1` benchmarks (`FastBlindPlan` 1-call hybrid arithmetic, `15.8 ms` `loops_and_gcd.xd` with 1-call `$fib_add_loop` & `$gcd`, `T = 16,000` Fibonacci, `5 × 10^12` Collatz/counter in `46.6 ms`, `165.3 ms` 100k & `2.06 s` **1M** `eid-v1` census, `pimp prove` Lean certificates, `3.75 s` Lean `4.37.0` verification, and 4-suite `speed_parity`).

---

## Quickstart CLI Examples

Build the release CLI:

```powershell
$env:RUSTC_WRAPPER = ""
cargo build --release -p pimp-cli
```

Run unified `.xd` scripts with dual-engine telemetry, canonical IDs, or `--json`:

```powershell
# Pure Church prelude (zero built-in operators):
.\target\release\pimp.exe run examples/prelude.xd --ids

# Unified Blind TIPL + higher-order Pimp hybrid arithmetic (all 6 evals fused to 1 Blind call!):
.\target\release\pimp.exe run examples/arithmetic_hybrid.xd --stats --ids

# Unified `loop` control flow: $fib_loop, multi-call $fib_add_loop, $swap_if, Rule B3 Collatz, 1-call fused $gcd:
.\target\release\pimp.exe run examples/loops_and_gcd.xd --stats

# Higher-order combinator erasure + T = 16,000 Fibonacci (3,344 digits in 1 Blind call):
.\target\release\pimp.exe run examples/higher_order_fib.xd --stats

# 5 trillion logical steps (5 x T = 10^12) in 46.6 ms:
.\target\release\pimp.exe run examples/collatz_accel.xd --stats

# Machine-readable JSON output:
.\target\release\pimp.exe run examples/arithmetic_hybrid.xd --json
```

Inspect canonical bijections, cross-compile & `--golf` compress `PID / PEID / FID <-> LID`, run formal proofs, run censuses up to 1M EIDs, or start the NDJSON RPC server:

```powershell
# Decode exact EID / FID / PEID / PFID integers:
.\target\release\pimp.exe decode-eid 6
.\target\release\pimp.exe decode-fid 4
.\target\release\pimp.exe decode-peid 1
.\target\release\pimp.exe decode-pfid 5

# Lossless EID <-> LID & single-pass canonical PID / PEID / FID -> LID compilation (with optional pure-beta --golf & consistent --json):
.\target\release\pimp.exe eid-to-lid 6
.\target\release\pimp.exe lid-to-eid 0
.\target\release\pimp.exe pid-to-lid 3065 --json
.\target\release\pimp.exe pid-to-lid 19 --golf --metric nodes --max-steps 20000 --max-nodes 8192 --json
.\target\release\pimp.exe peid-to-lid 1 --golf --metric blc --au --json
.\target\release\pimp.exe fid-to-lid 1
.\target\release\pimp.exe compile-pid examples/arithmetic_hybrid.xd '$poly'
.\target\release\pimp.exe symbolic-lid 49893849

# Unified formal prover (Limb BlcVerify.lean + Blind Lean 4 never_zero certificates):
.\target\release\pimp.exe prove lid 441
.\target\release\pimp.exe prove eid 7 --json
.\target\release\pimp.exe prove pid 16669 1,1,0,0 1

# Pure-beta evaluation & parallel normal-form censuses (add --json for machine output):
.\target\release\pimp.exe eval-eid 7 --json
.\target\release\pimp.exe census-eid 0 100000
.\target\release\pimp.exe census-eid 0 1000000
.\target\release\pimp.exe census-fid 0 1000 --json
.\target\release\pimp.exe census-peid 0 1000 --json

# Stateful NDJSON RPC server (protocol `pimp-rpc-1`, 8 methods over stdin/stdout):
.\target\release\pimp.exe rpc
```

---

## Workspace Layout

- `crates/pimp-codec` — Exact `BigUint` `gamma`, `eid-v1`, `fid-v1`, `peid-v1`, `pfid-v1` codecs, canonical lambda/JS formatters, `Limb-TILC` `EID <-> LID` interop, and single-pass canonical `PID / PEID / FID / PFID -> LID` pure-$\beta$ compiler (`wasm32`-clean).
- `crates/pimp-eval` — Pure-$\beta$ + native Church `Nat` + $O(1)$ constant-lambda evaluator, 94-rule affine progression census engine (`affine.rs`), `SymNat` symbolic naturals, hash-consed iterative `DagEngine` (`8,192`-node `to_expr` cap & `Repeat` fusion), reusable `EvalSession` (`eval_lid` direct fast path, lazy warm `TreeProver`, `prove_expr_if_open`), `Y`-safe `Limb-TILC v0.9.0` partial-eval (`dag_to_nodes`)/symbolic/golf (`GolfResult::link_steps`)/prover bridge (`prove_bridge.rs`), `Blind-TIPL v2.9.1` persistent-`Pool` Rules B1–B4 bridge, `FastBlindPlan` `RegionIr` fusion & multi-call `loop` body fusion (`loop_fuse.rs`), parallel census engine with zero-alloc `u64` `ChunkAcc`, and 4-suite `speed_parity` regression suite (`wasm32`-clean).
- `crates/pimp-xd` — Strict JS-like unified `.xd` parser with unified `loop` (`for` / `for..while` / `while`), Blind TIPL `program` compiler, auto-canonical register permutation, transitive `PID`-merging compiler, sandboxed relative `import` loader, and 3-tier `XdSession` runtime (`wasm32`-clean core).
- `crates/pimp-cli` — Command-line interface (`decode-*`, `eid-to-lid`, `lid-to-eid`, `pid-to-lid [--golf] [--json]`, `peid-to-lid [--golf] [--json]`, `fid-to-lid`, `compile-pid`, `symbolic-lid`, `prove`, `eval-eid`, `census-*`, `run`, `rpc`, `--json`) and zero-dependency RFC-8259 JSON/RPC engine (`pimp-rpc-1` harmonized with `limb-rpc-1`, 8 methods).
- `examples/` — Reproducible `.xd` demonstrations (`prelude.xd`, `arithmetic_hybrid.xd`, `loops_and_gcd.xd`, `higher_order_fib.xd`, `collatz_accel.xd`).
- `python/pimp/oracle.py` — Independent zero-float Python reference implementation for `eid-v1`, `fid-v1`, `peid-v1`, `pfid-v1`, and pure-$\beta$ evaluation.
- `lean-toolchain` — Root Lean toolchain pin (`leanprover/lean4:v4.37.0`), unified with `Blind-TIPL` and `Limb-TILC`.
- `lean/Pimp/` — Machine-checked Lean `4.37.0` proof suite (**9 modules, 71 audited theorems, `3.75 s`, 0 warnings, 0 `sorryAx`, 0 custom axioms**):
  - `Gamma.lean` — Elias-gamma bijection & affine laws (5 theorems)
  - `Eid.lean` — `eid-v1` 4-regime node-header bijection, `Nat` closed form, golden vectors `0..8` (14 theorems)
  - `Fid.lean` — `fid-v1` header bijection, `FID(8 * eid)` wrapper law, golden vectors (7 theorems)
  - `Peid.lean` — `peid-v1` / `pfid-v1` PID-table delta-gap bijections, empty-table laws, `PEID(1)` (8 theorems)
  - `Semantics.lean` — pure-$\beta$ Church numeral fast-path soundness, `Repeat` fusion, and `nat_const_lam_sound` (10 theorems)
  - `PidCompile.lean` — canonical `PID -> LID` pure-$\beta$ Church combinators (`succ`, `isPos`, `and`, Kleene `pred`, `sub`, `delta_min_identities`, `tuple3`, `blind_add_pid_sound`, `blind_call_unguarded_sound`) (10 theorems)
  - `Affine.lean` — pure-$\beta$ reduction laws (`beta_id_apply`, `beta_ii_apply`, `beta_zero_apply_any`, `beta_k_apply`, `beta_lam_zero_apply`) and exact `eid-v1` affine progression & decode-inverse theorems for `36*q + 1` (`I T`), `18*q + 7` (`0 T`), and `72*q + 33` (`λv0. 0 T`) (17 theorems)
  - `Format.lean` & `Audit.lean` — `#print axioms` verification entrypoints covering all 71 theorems.
- `scripts/verify_all.ps1` — Full 7-stage end-to-end verification gate (Windows PowerShell 5.1 compatible).
- `scripts/verify_lean.ps1` — Standalone Lean `4.37.0` compile & axiom audit script.

---

## Verification

Run the complete verification gate (zero-float audit, full workspace tests including 4-suite `speed_parity`, `rpc`, `demos`, `cross_oracle`, `differential`, strict clippy, `wasm32` check, Python oracle, Rust-vs-Python differential cross-check on `EID`/`FID`/`PEID`/`PFID 0..50`, and all **9 Lean `4.37.0` modules / 71 theorems** in `3.75 s`):

```powershell
.\scripts\verify_all.ps1
```

Or verify only the Lean `4.37.0` formal proofs:

```powershell
.\scripts\verify_lean.ps1
```
