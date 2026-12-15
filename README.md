# Pimp (`v0.1.0`)

**Pimp** is a canonical functional language and dual-engine runtime bridging **Limb v0.7.0** (pure-$\beta$ $\lambda$-calculus, `LID`) and **Blind v2.7.0** (canonical TIPL counter machines, `PID`) under four strict invariants:

- **Zero floating-point arithmetic (`0` floats)** across all Rust crates, Python oracle, and formal proofs.
- **Zero built-in arithmetic operators** — arithmetic lives purely in Church $\lambda$-functions or embedded Blind TIPL `program`s.
- **Four exact, gapless, duplicate-free bijections over $\mathbb{N}$:**
  - `eid-v1`: $\mathbb{N} \leftrightarrow \mathsf{Expr}$ (pure-$\beta$ $\lambda$-expressions + native Church `Nat`)
  - `fid-v1`: $\mathbb{N} \leftrightarrow \mathsf{Func}$ (`k` parameters, `s` sequential assignments, `m >= 1` outputs)
  - `peid-v1`: $\mathbb{N} \leftrightarrow (\vec{P},\, \mathsf{Expr}(|\vec{P}|))$ (bridged expressions with delta-gap sorted Blind `PID` tables)
  - `pfid-v1`: $\mathbb{N} \leftrightarrow (\vec{P},\, \mathsf{Func}(|\vec{P}|))$ (bridged functions with delta-gap sorted Blind `PID` tables)
- **Dual-engine acceleration:** Stage 1 (`Limb v0.7.0`) partially evaluates and erases higher-order closures around opaque `PID`s and `Nat`s; Stage 2 (`Blind v2.7.0`) executes CPS Church-$W$-tuples and fuses iterated steppers (`$step_of` + `$tuple`) into single `T = n` `Blind::Pool` calls (up to $T = 10^{12}$+ ticks in milliseconds).
- **`wasm32`-clean core crates:** `pimp-codec`, `pimp-eval`, and `pimp-xd` compile cleanly to `wasm32-unknown-unknown`.

---

## Documentation

- [docs/FORMAT.md](docs/FORMAT.md) — Frozen `v0.1.0` bijection specifications (`gamma`, `eid-v1`, `fid-v1`, `peid-v1`, `pfid-v1`), `EID <-> LID` three-regime interop, golden reference vectors, and Lean 4 theorem summary.
- [docs/SEMANTICS.md](docs/SEMANTICS.md) — Pure-$\beta$ + Church `Nat` + `SymNat` + `Repeat` fusion semantics, Blind `PID` CPS/$W$-tuple/`T = n` acceleration, unified `.xd` grammar, and two-stage dual-engine pipeline.
- [docs/BENCHMARKS.md](docs/BENCHMARKS.md) — Reproducible CLI benchmarks (hybrid arithmetic, `T = 16,000` Fibonacci, `5 × 10^12` Collatz/counter steps, symbolic `LID(49893849)` tower, and 100k `eid-v1` census).

---

## Quickstart CLI Examples

Build the release CLI:

```powershell
$env:RUSTC_WRAPPER = ""
cargo build --release -p pimp-cli
```

Run unified `.xd` scripts with dual-engine telemetry and canonical IDs:

```powershell
# Pure Church prelude (zero built-in operators):
.\target\release\pimp.exe run examples/prelude.xd --ids

# Unified Blind TIPL + higher-order Pimp hybrid arithmetic:
.\target\release\pimp.exe run examples/arithmetic_hybrid.xd --stats --ids

# Higher-order combinator erasure + T = 16,000 Fibonacci (3,344 digits in 1 Blind call):
.\target\release\pimp.exe run examples/higher_order_fib.xd --stats

# 5 trillion logical steps (5 x T = 10^12) including 46b Halting & 43b Cycling Collatz:
.\target\release\pimp.exe run examples/collatz_accel.xd --stats
```

Inspect canonical bijections, `Limb` interop, symbolic towers, and normal-form censuses:

```powershell
# Decode exact EID / FID / PEID / PFID integers:
.\target\release\pimp.exe decode-eid 6
.\target\release\pimp.exe decode-fid 4
.\target\release\pimp.exe decode-peid 1
.\target\release\pimp.exe decode-pfid 5

# Lossless EID <-> LID interop & symbolic tower analysis:
.\target\release\pimp.exe eid-to-lid 6
.\target\release\pimp.exe lid-to-eid 0
.\target\release\pimp.exe symbolic-lid 49893849

# Pure-beta evaluation & parallel normal-form censuses:
.\target\release\pimp.exe eval-eid 7
.\target\release\pimp.exe census-eid 0 100000
.\target\release\pimp.exe census-fid 0 1000
.\target\release\pimp.exe census-peid 0 1000
```

---

## Workspace Layout

- `crates/pimp-codec` — Exact `BigUint` `gamma`, `eid-v1`, `fid-v1`, `peid-v1`, `pfid-v1` codecs, canonical lambda/JS formatters, and `Limb` `EID <-> LID` interop (`wasm32`-clean).
- `crates/pimp-eval` — Pure-$\beta$ + native Church `Nat` evaluator, `SymNat` symbolic naturals, hash-consed iterative DAG evaluator with `Repeat` fusion, `Limb v0.7.0` partial-eval/symbolic bridge, `Blind v2.7.0` CPS/`T = n` runtime bridge, and parallel census engine (`wasm32`-clean).
- `crates/pimp-xd` — Strict JS-like unified `.xd` parser (zero whitespace juxtaposition), Blind TIPL `program` compiler, transitive `PID`-merging compiler, sandboxed relative `import` loader, and dual-engine script runner (`wasm32`-clean core).
- `crates/pimp-cli` — Command-line interface (`decode-*`, `eid-to-lid`, `lid-to-eid`, `symbolic-lid`, `eval-eid`, `census-*`, `run`).
- `examples/` — Reproducible `.xd` demonstrations (`prelude.xd`, `arithmetic_hybrid.xd`, `higher_order_fib.xd`, `collatz_accel.xd`).
- `python/pimp/oracle.py` — Independent zero-float Python reference implementation for `eid-v1`, `fid-v1`, `peid-v1`, `pfid-v1`, and pure-$\beta$ evaluation.
- `lean/Pimp/` — Machine-checked Lean `4.36.0` proof suite (**7 modules, 43 audited theorems, 0 `sorry`, 0 custom axioms**):
  - `Gamma.lean` — Elias-gamma bijection & affine laws (5 theorems)
  - `Eid.lean` — `eid-v1` 4-regime node-header bijection, `Nat` closed form, golden vectors `0..8` (14 theorems)
  - `Fid.lean` — `fid-v1` header bijection, `FID(8 * eid)` wrapper law, golden vectors (7 theorems)
  - `Peid.lean` — `peid-v1` / `pfid-v1` PID-table delta-gap bijections, empty-table laws, `PEID(1)` (8 theorems)
  - `Semantics.lean` — pure-$\beta$ Church numeral fast-path soundness & `Repeat` fusion (9 theorems)
  - `Format.lean` & `Audit.lean` — `#print axioms` verification entrypoints.
- `scripts/verify_all.ps1` — Full 7-stage end-to-end verification gate (Windows PowerShell 5.1 compatible).
- `scripts/verify_lean.ps1` — Standalone Lean `4.36.0` compile & axiom audit script.

---

## Verification

Run the complete verification gate (zero-float audit, workspace tests, strict clippy, `wasm32` check, Python oracle, Rust-vs-Python differential cross-check on `EID`/`FID`/`PEID`/`PFID 0..50`, and all 7 Lean 4.36.0 modules / 43 theorems):

```powershell
.\scripts\verify_all.ps1
```

Or verify only the Lean 4.36.0 formal proofs:

```powershell
.\scripts\verify_lean.ps1
```
