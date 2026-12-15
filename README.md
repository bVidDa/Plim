# Pimp (`v0.2.0`)

**Pimp** is a canonical functional language and dual-engine runtime bridging **Limb v0.7.0** (pure-$\beta$ $\lambda$-calculus, `LID`) and **Blind v2.7.0** (canonical TIPL counter machines, `PID`) under four strict invariants:

- **Zero floating-point arithmetic (`0` floats)** across all Rust crates, JSON/RPC surfaces, Python oracle, and formal proofs.
- **Zero built-in arithmetic operators** — arithmetic lives purely in Church $\lambda$-functions or embedded Blind TIPL `program`s.
- **Four exact, gapless, duplicate-free bijections over $\mathbb{N}$ (frozen `v0.1.0`, zero breaking changes):**
  - `eid-v1`: $\mathbb{N} \leftrightarrow \mathsf{Expr}$ (pure-$\beta$ $\lambda$-expressions + native Church `Nat`)
  - `fid-v1`: $\mathbb{N} \leftrightarrow \mathsf{Func}$ (`k` parameters, `s` sequential assignments, `m >= 1` outputs)
  - `peid-v1`: $\mathbb{N} \leftrightarrow (\vec{P},\, \mathsf{Expr}(|\vec{P}|))$ (bridged expressions with delta-gap sorted Blind `PID` tables)
  - `pfid-v1`: $\mathbb{N} \leftrightarrow (\vec{P},\, \mathsf{Func}(|\vec{P}|))$ (bridged functions with delta-gap sorted Blind `PID` tables)
- **Unified `loop` control flow & `XdSession` 3-tier fast dispatch:**
  - Single `loop(e0, ...) [for (n)] [while (c)] { ... return ... }` construct covering bounded `for`, guarded `for..while`, conditional `if` (`for (1) while (cond)`), and unbounded `while` with auto-canonical Blind register permutation.
  - Warm `EvalSession` (`pids.is_empty()` bypass), persistent `Blind::Pool`, `FastBlindPlan` `RegionIr` fusion (fusing multi-call Blind pipelines into 1 `Pool` call), Stage 1 `Y`-safe `Limb` partial evaluation, and Rules B1–B4 (including `Pool::evaluate(..., Some(g))` early stop and `first_zero_until` certified `EvalStatus::NonTerminating`).
- **Canonical cross-engine compilation & stateful NDJSON RPC (`pimp-rpc-1`):**
  - Pure-$\beta$ Church CPS compiler (`PID / PEID / FID / PFID -> LID`) covering all 18 ordinary + 4 `CALL` TIPL shapes (`$add` = 19 normal-form `Limb` nodes; 100% bit-exact parity `Limb == Blind` on `PID 1..=50`), plus lazy `.xd -> PID` fusion (`compile-pid`).
  - Persistent `pimp rpc` server (`pimp-rpc-1`, 7 methods, zero floats, base-10 string `BigUint`s) and `--json` CLI output.
- **`wasm32`-clean core crates:** `pimp-codec`, `pimp-eval`, and `pimp-xd` compile cleanly to `wasm32-unknown-unknown`.

---

## Documentation

- [docs/FORMAT.md](docs/FORMAT.md) — Bijection specifications (`gamma`, `eid-v1`, `fid-v1`, `peid-v1`, `pfid-v1`), `EID <-> LID` interop, canonical `PID / PEID / FID / PFID -> LID` compilation, golden vectors, and 8-module / 54-theorem Lean 4 summary.
- [docs/SEMANTICS.md](docs/SEMANTICS.md) — Pure-$\beta$ + Church `Nat` + $O(1)$ constant-lambda rule + `SymNat` + `Repeat` fusion, unified `loop` construct & auto-canonical permutation, Blind `PID` Rules B1–B4, and `XdSession` 3-tier fast dispatch with `Y`-safe `Limb` optimization & `FastBlindPlan` fusion.
- [docs/BRIDGE_CONTRACT.md](docs/BRIDGE_CONTRACT.md) — Full `pimp-rpc-1` NDJSON protocol specification (`pimp rpc`, all 7 methods, envelopes, exact integer wire rules, `MAX_JSON_DEPTH = 64`, and CLI `--json` flags).
- [docs/BENCHMARKS.md](docs/BENCHMARKS.md) — Reproducible `v0.2.0` benchmarks (`FastBlindPlan` 1-call hybrid arithmetic, `loops_and_gcd.xd`, `T = 16,000` Fibonacci, `5 × 10^12` Collatz/counter in `59 ms`, 100k `eid-v1` census with `0` limits, and the `speed_parity` regression suite).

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

# Unified `loop` control flow: auto-canonical $fib_loop, $swap_if, Rule B3 Collatz, Euclidean $gcd:
.\target\release\pimp.exe run examples/loops_and_gcd.xd --stats

# Higher-order combinator erasure + T = 16,000 Fibonacci (3,344 digits in 1 Blind call):
.\target\release\pimp.exe run examples/higher_order_fib.xd --stats

# 5 trillion logical steps (5 x T = 10^12) in 59 ms:
.\target\release\pimp.exe run examples/collatz_accel.xd --stats

# Machine-readable JSON output:
.\target\release\pimp.exe run examples/arithmetic_hybrid.xd --json
```

Inspect canonical bijections, cross-compile `PID / PEID / FID <-> LID`, run censuses, or start the NDJSON RPC server:

```powershell
# Decode exact EID / FID / PEID / PFID integers:
.\target\release\pimp.exe decode-eid 6
.\target\release\pimp.exe decode-fid 4
.\target\release\pimp.exe decode-peid 1
.\target\release\pimp.exe decode-pfid 5

# Lossless EID <-> LID & canonical PID / PEID / FID -> LID compilation:
.\target\release\pimp.exe eid-to-lid 6
.\target\release\pimp.exe lid-to-eid 0
.\target\release\pimp.exe pid-to-lid 3065
.\target\release\pimp.exe peid-to-lid 1
.\target\release\pimp.exe fid-to-lid 1
.\target\release\pimp.exe compile-pid examples/arithmetic_hybrid.xd '$poly'
.\target\release\pimp.exe symbolic-lid 49893849

# Pure-beta evaluation & parallel normal-form censuses (add --json for machine output):
.\target\release\pimp.exe eval-eid 7 --json
.\target\release\pimp.exe census-eid 0 100000
.\target\release\pimp.exe census-fid 0 1000 --json
.\target\release\pimp.exe census-peid 0 1000 --json

# Stateful NDJSON RPC server (protocol `pimp-rpc-1` over stdin/stdout):
.\target\release\pimp.exe rpc
```

---

## Workspace Layout

- `crates/pimp-codec` — Exact `BigUint` `gamma`, `eid-v1`, `fid-v1`, `peid-v1`, `pfid-v1` codecs, canonical lambda/JS formatters, `Limb` `EID <-> LID` interop, and canonical `PID / PEID / FID / PFID -> LID` pure-$\beta$ compiler (`wasm32`-clean).
- `crates/pimp-eval` — Pure-$\beta$ + native Church `Nat` + $O(1)$ constant-lambda evaluator, `SymNat` symbolic naturals, hash-consed iterative `DagEngine` with `Repeat` fusion, reusable `EvalSession`, `Y`-safe `Limb v0.7.0` partial-eval/symbolic bridge, `Blind v2.7.0` persistent-`Pool` Rules B1–B4 bridge & `FastBlindPlan` `RegionIr` fusion, parallel census engine, and `speed_parity` regression suite (`wasm32`-clean).
- `crates/pimp-xd` — Strict JS-like unified `.xd` parser with unified `loop` (`for` / `for..while` / `while`), Blind TIPL `program` compiler, auto-canonical register permutation, transitive `PID`-merging compiler, sandboxed relative `import` loader, and 3-tier `XdSession` runtime (`wasm32`-clean core).
- `crates/pimp-cli` — Command-line interface (`decode-*`, `eid-to-lid`, `lid-to-eid`, `pid-to-lid`, `peid-to-lid`, `fid-to-lid`, `compile-pid`, `symbolic-lid`, `eval-eid`, `census-*`, `run`, `rpc`, `--json`) and zero-dependency RFC-8259 JSON/RPC engine (`pimp-rpc-1`).
- `examples/` — Reproducible `.xd` demonstrations (`prelude.xd`, `arithmetic_hybrid.xd`, `loops_and_gcd.xd`, `higher_order_fib.xd`, `collatz_accel.xd`).
- `python/pimp/oracle.py` — Independent zero-float Python reference implementation for `eid-v1`, `fid-v1`, `peid-v1`, `pfid-v1`, and pure-$\beta$ evaluation.
- `lean/Pimp/` — Machine-checked Lean `4.36.0` proof suite (**8 modules, 54 audited theorems, `4.11 s`, 0 `sorry`, 0 custom axioms**):
  - `Gamma.lean` — Elias-gamma bijection & affine laws (5 theorems)
  - `Eid.lean` — `eid-v1` 4-regime node-header bijection, `Nat` closed form, golden vectors `0..8` (14 theorems)
  - `Fid.lean` — `fid-v1` header bijection, `FID(8 * eid)` wrapper law, golden vectors (7 theorems)
  - `Peid.lean` — `peid-v1` / `pfid-v1` PID-table delta-gap bijections, empty-table laws, `PEID(1)` (8 theorems)
  - `Semantics.lean` — pure-$\beta$ Church numeral fast-path soundness, `Repeat` fusion, and `nat_const_lam_sound` (10 theorems)
  - `PidCompile.lean` — canonical `PID -> LID` pure-$\beta$ Church combinators (`succ`, `isPos`, `and`, Kleene `pred`, `sub`, `delta_min_identities`, `tuple3`, `blind_add_pid_sound`, `blind_call_unguarded_sound`) (10 theorems)
  - `Format.lean` & `Audit.lean` — `#print axioms` verification entrypoints covering all 54 theorems.
- `scripts/verify_all.ps1` — Full 7-stage end-to-end verification gate (Windows PowerShell 5.1 compatible).
- `scripts/verify_lean.ps1` — Standalone Lean `4.36.0` compile & axiom audit script.

---

## Verification

Run the complete verification gate (zero-float audit, full workspace tests including `speed_parity`, `rpc`, `demos`, `cross_oracle`, `differential`, strict clippy, `wasm32` check, Python oracle, Rust-vs-Python differential cross-check on `EID`/`FID`/`PEID`/`PFID 0..50`, and all 8 Lean 4.36.0 modules / 54 theorems):

```powershell
.\scripts\verify_all.ps1
```

Or verify only the Lean 4.36.0 formal proofs:

```powershell
.\scripts\verify_lean.ps1
```
