# Pimp-PLIM (`v0.5.0-rc2`)

**Pimp-PLIM** (PyPI: `pimp-plim`, GitHub / local repository: [`Plim`](https://github.com/bVidDa/Plim)) defines four exact, gapless, duplicate-free bijections over $\mathbb{N}$ — `eid-v1`, `fid-v1`, `peid-v1`, and `pfid-v1` (wire-frozen since `v0.1.0`) — paired with the unified `.xd` language (`program`, `function`, `loop`) bridging [**Blind-TIPL**](https://github.com/bVidDa/Blind) (`v3.0.0`) and [**Limb-TILC**](https://github.com/bVidDa/Limb) (`v1.0.0`).
Every codec, evaluator, compiler, RPC surface, and proof runs with **zero floating-point arithmetic (`0` `f32`/`f64`)**, **zero built-in arithmetic operators**, and **pure-$\beta$ semantics without $\eta$-conversion** (`I = λv0. v0 ≠ Nat(1)`).
Uncertified runtime cycles (`EvalStatus::Cycle`) are strictly separated from formally certified divergence (`EvalStatus::NonTerminating`, promoted only via `limb_prove::tree::prove_tree` or Blind's `Pool::first_zero_until` returning `StopResult::Never`).

## Canonical Bijections (Frozen `v0.1.0`)

| Format | Domain | Description |
|---|---|---|
| `eid-v1` | $\mathbb{N} \leftrightarrow \mathsf{Expr}(d_0)$ | Pure-$\beta$ $\lambda$-expressions with native Church `Nat` constants (`GAMMA = 8`) |
| `fid-v1` | $\mathbb{N} \leftrightarrow \mathsf{Func}(d_0)$ | Functions with $k$ parameters, $s$ sequential assignments, and $m \ge 1$ outputs |
| `peid-v1` | $\mathbb{N} \leftrightarrow (\vec{P},\, \mathsf{Expr}(\|\vec{P}\|))$ | Expressions bridged to a delta-gap sorted table of positive Blind `PID`s |
| `pfid-v1` | $\mathbb{N} \leftrightarrow (\vec{P},\, \mathsf{Func}(\|\vec{P}\|))$ | Multi-output functions bridged to a delta-gap sorted Blind `PID` table |

## Verified Results

| Verification Target | Reproducible Command | Measured Result |
|---|---|---|
| Workspace tests, clippy, `wasm32` & zero-float gate | `.\scripts\verify_all.ps1` | `124/124` Rust tests pass (`0` failures), `0` clippy warnings, `0` floats across `41` Rust/Python files, `39` `.rs` files (all `< 500` LOC, max `489`), `wasm32-unknown-unknown` clean |
| `57`-PID `Limb == Blind` & `--golf` parity | `cargo test -p pimp-eval --test speed_parity --release` | `PID 1..=50`, `415`, `$dup`, `$add` (`19` NF nodes), `$sub`, `$mul`, `$fib`, `$counter`: `100 %` bit-exact `Limb == Blind` (`>= 500` register checks) before & after `--golf` |
| `94`-rule pure-$\beta$ affine `eid-v1` census | `.\target\release\pimp.exe census-eid 0 1000000` | `70.27 %` affine hit rate on `0..100,000` (`165.3 ms`, `~605k EIDs/s`, `100.00 %` resolved); **`1,000,000` EIDs in `2.06 s`** (`~486k EIDs/s`, `99.9936 %` resolved) |
| Loop fusion & trillion-tick acceleration | `.\target\release\pimp.exe run examples/loops_and_gcd.xd --stats` | `loops_and_gcd.xd` in `15.8 ms` (`$fib_add_loop(100)` & `$gcd` fused to `blind_calls = 1`); `collatz_accel.xd` (`5 × 10^12` ticks) in `46.6 ms`; `higher_order_fib.xd` (`F_16000`, `3,344` digits) in `10.1 ms` |
| Machine-checked Lean `4.37.0` proofs | `.\scripts\verify_lean.ps1` | `leanprover/lean4:v4.37.0`: `9` modules / `71` audited theorems / `0` `sorry` / `0` custom axioms in `3.75 s` |

## Ecosystem Architecture

```text
┌─────────────────────────────────────────────────────────────────────────┐
│  Pimp-PLIM  (v0.5.0) — Unified .xd language & dual-engine compiler      │
│  github.com/bVidDa/Plim · EID / FID / PEID / PFID · pimp-rpc-1          │
│  Pure-β functions + loops fused into Blind PIDs & Limb LIDs · Lean 4    │
└───────────────────┬─────────────────────────────────┬───────────────────┘
                    │ depends on                      │ depends on
                    ▼                                 ▼
┌────────────────────────────────────┐  ┌─────────────────────────────────┐
│  Blind-TIPL  (v3.0.0)              │  │  Limb-TILC  (v1.0.0)            │
│  github.com/bVidDa/Blind           │  │  github.com/bVidDa/Limb         │
│  Bijective counter machines (PID)  │  │  Bijective pure-β λ-calc (LID)  │
│  PhaseAtlas · La Gran Tabla · ITS  │  │  BLC 4..=42 · Ω_λ · BB_λ · Golf │
│  GF(2)/MCM · MCP · WASM · Lean 4   │  │  limb-rpc-1 · 5 deps · Lean 4   │
└────────────────────────────────────┘  └────────────────┬────────────────┘
                                                         │ opt-in crate
                                                         │ (crates/limb-blind)
                                                         └─► Blind-TIPL
```

## 60 Seconds with Blind-TIPL + Limb-TILC + Pimp-PLIM

Clone the three sibling repositories into a shared parent directory, build `pimp-cli`, run fused `.xd` execution, cross-compile a Blind `PID` to a pure-$\beta$ `Limb` `LID`, formally prove $\Omega$ divergence, and run the 7-stage verification gate:

```powershell
# 1. Clone sibling repositories side by side
git clone https://github.com/bVidDa/Blind
git clone https://github.com/bVidDa/Limb
git clone https://github.com/bVidDa/Plim
cd Plim

# 2. Build the optimized CLI (clear RUSTC_WRAPPER on Windows if set)
$env:RUSTC_WRAPPER = ""
cargo build --release -p pimp-cli

# 3. Run fused loops & Euclidean GCD (blind_calls = 1 on $fib_add_loop & $gcd)
.\target\release\pimp.exe run examples/loops_and_gcd.xd --stats

# 4. Compile Blind $add (PID 3065) to canonical pure-beta Limb LID (19 NF nodes)
.\target\release\pimp.exe pid-to-lid 3065 --json

# 5. Formally prove Omega (LID 441) divergence via Limb BlcVerify.lean
.\target\release\pimp.exe prove lid 441 --json

# 6. Run the full 7-stage gate (tests, clippy, wasm32, Python oracle, Lean 4.37.0)
.\scripts\verify_all.ps1
```

To switch root `Cargo.toml` between local sibling checkouts and pinned GitHub tags (`v3.0.0` / `v1.0.0`), run `.\scripts\switch_deps.ps1 -Mode github` or copy `.cargo/config.toml.example` to `.cargo/config.toml`.

## Workspace & Examples

- **`crates/pimp-codec`** (`wasm32`-clean): `eid-v1`, `fid-v1`, `peid-v1`, `pfid-v1` codecs, `EID <-> LID` interop, and single-pass canonical `PID / PEID / FID / PFID -> LID` pure-$\beta$ compiler.
- **`crates/pimp-eval`** (`wasm32`-clean): `EvalSession` (direct `eval_lid`, `94`-rule `affine.rs` census, `DagEngine` with `SymNat` / `Repeat` fusion and `8,192`-node `to_expr` cap, warm `TreeProver`), `Y`-safe `Limb` partial evaluation, `Blind` persistent-`Pool` Rules B1–B4, `FastBlindPlan` + `loop_fuse.rs` 4-phase epilogue, and `prove_bridge.rs` (`prove` + `--golf`).
- **`crates/pimp-xd`** (`wasm32`-clean core): strict JS-like `.xd` parser, unified `loop` compiler with auto-canonical register permutation, sandboxed relative `import`, and 3-tier `XdSession`.
- **`crates/pimp-cli`**: CLI (`decode-*`, `eid-to-lid`, `lid-to-eid`, `pid-to-lid [--golf]`, `peid-to-lid [--golf]`, `fid-to-lid`, `compile-pid`, `symbolic-lid`, `prove`, `eval-eid`, `census-*`, `run`, `rpc`) and zero-dependency RFC-8259 JSON/NDJSON engine (`pimp-rpc-1`).
- **`python/pimp/oracle.py`**: independent zero-float Python reference oracle for `eid-v1`, `fid-v1`, `peid-v1`, `pfid-v1`, and pure-$\beta$ evaluation.
- **`lean/Pimp/`**: `9` Lean `4.37.0` modules (`Gamma`, `Eid`, `Fid`, `Peid`, `Semantics`, `PidCompile`, `Affine`, `Format`, `Audit`) totaling `71` audited theorems (`lean-toolchain` pinned to `leanprover/lean4:v4.37.0`).
- **`examples/` (`9` scripts)**:
  - Pure Church & `.xd` fundamentals: `prelude.xd`, `arithmetic.xd`, `binomial_inverse.xd`, `counter_machine.xd`, `stern_brocot.xd`
  - Hybrid Blind + Pimp fusion & acceleration: `arithmetic_hybrid.xd`, `loops_and_gcd.xd`, `higher_order_fib.xd`, `collatz_accel.xd`

## For AI Agents

- Read [AGENTS.md](AGENTS.md) before modifying code for non-negotiable invariants, repository boundaries (`Plim` vs `Blind` vs `Limb`), and dependency switching (`scripts/switch_deps.ps1`, `.cargo/config.toml.example`).
- Use `pimp rpc` (`pimp-rpc-1`, `8` stateful NDJSON methods over `stdin`/`stdout`, harmonized with `limb-rpc-1`) as the machine-readable interface — see [docs/BRIDGE_CONTRACT.md](docs/BRIDGE_CONTRACT.md).
- Consult [docs/DEAD_ENDS.md](docs/DEAD_ENDS.md) before modifying `affine.rs`, `loop_fuse.rs`, or `dag.rs`, and run `.\scripts\verify_all.ps1` before concluding any change.

## Documentation & History

- [docs/FORMAT.md](docs/FORMAT.md) — Bijection specifications (`gamma`, `eid-v1`, `fid-v1`, `peid-v1`, `pfid-v1`), `EID <-> LID` interop, `PID -> LID` compilation, and golden vectors.
- [docs/SEMANTICS.md](docs/SEMANTICS.md) — Pure-$\beta$ + Church `Nat` semantics, `SymNat`/`Repeat` fusion, `94`-rule affine fast path, unified `loop`, Blind Rules B1–B4, and `XdSession`.
- [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md) — 4-crate DAG, 3-tier execution and fusion pipeline, `Limb`/`Blind` integrations, and ecosystem responsibility boundaries.
- [docs/BENCHMARKS.md](docs/BENCHMARKS.md) — Reproducible CLI demonstrations, `100k`/`1M` census runs, `pimp prove` certificates, and 4-suite `speed_parity` results.
- [docs/BRIDGE_CONTRACT.md](docs/BRIDGE_CONTRACT.md) — `pimp-rpc-1` NDJSON protocol (`8` methods), exact wire rules, `limb-rpc-1` harmonization, and CLI `--json` schemas.
- [docs/DEAD_ENDS.md](docs/DEAD_ENDS.md) — Documented failed optimizations and exact conditions required to reopen them.
- [CHANGELOG.md](CHANGELOG.md) — Version history from `v0.1.0` through `v0.5.0-rc2`.

## License

Dual-licensed under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE), at your option.
