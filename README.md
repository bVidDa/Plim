# Pimp-PLIM (`v0.6.0`)

**Pimp-PLIM** (GitHub / local repository: [`Plim`](https://github.com/bVidDa/Plim)) defines four exact, gapless, duplicate-free bijections over $\mathbb{N}$ — `eid-v1`, `fid-v1`, `peid-v1`, and `pfid-v1` (wire-frozen since `v0.1.0`) — paired with the unified `.xd` language (`program`, `function`, `loop`) bridging [**Blind-TIPL**](https://github.com/bVidDa/Blind) (`v3.1.0`) and [**Limb-TILC**](https://github.com/bVidDa/Limb) (`v1.1.0`).
Every codec, evaluator, compiler, RPC surface, and proof runs with **zero floating-point arithmetic (`0` `f32`/`f64`)**, **zero built-in arithmetic operators**, and **pure-$\beta$ semantics without $\eta$-conversion** (`I = λv0. v0 ≠ Nat(1)`).
Uncertified runtime cycles (`EvalStatus::Cycle`) are strictly separated from formally certified divergence (`EvalStatus::NonTerminating`, promoted only via `limb_prove::tree::prove_tree` or Blind's `Pool::first_zero_until` returning `StopResult::Never`).

## Canonical Bijections (Frozen `v0.1.0`)

| Format | Domain | Description |
|---|---|---|
| `eid-v1` | $\mathbb{N} \leftrightarrow \mathsf{Expr}(d_0)$ | Pure-$\beta$ $\lambda$-expressions with native Church `Nat` constants (`GAMMA = 8`) |
| `fid-v1` | $\mathbb{N} \leftrightarrow \mathsf{Func}(d_0)$ | Functions with $k$ parameters, $s$ sequential assignments, and $m \ge 1$ outputs |
| `peid-v1` | $\mathbb{N} \leftrightarrow (\vec{P},\, \mathsf{Expr}(\|\vec{P}\|))$ | Expressions bridged to a delta-gap sorted table of positive Blind `PID`s |
| `pfid-v1` | $\mathbb{N} \leftrightarrow (\vec{P},\, \mathsf{Func}(\|\vec{P}\|))$ | Multi-output functions bridged to a delta-gap sorted Blind `PID` table |

## Verified Results (`v0.6.0`)

| Verification Target | Reproducible Command | Measured Result |
|---|---|---|
| Workspace tests, clippy, `wasm32` & zero-float gate | `.\scripts\verify_all.ps1` | `153/153` Rust tests pass (`0` failures), `0` clippy warnings, `0` floats across `64` Rust/Python files, `62` `.rs` files (all `< 500` LOC, max `486`), `wasm32-unknown-unknown` clean |
| `0`-open `1M` `eid-v1` push-sieve census | `.\target\release\pimp.exe census-eid 0 1000000 --summary-only --json` | **`0` open** (`999,752` NFs, `248` cycles / `10` certified `non_terminating`, `0` limits): **`195.2 ms`** `--summary-only` (`~5.12M EIDs/s`, `O(1)` RAM) and **`380.0 ms`** full (`~2.63M EIDs/s`) |
| Loop compaction, nested/`if` fusion & trillion ticks | `.\target\release\pimp.exe run examples/loops_and_gcd.xd --stats` | `$fib_add_loop` compacted `7 -> 3` regs & `$gcd` `17 -> 9` regs (`blind_calls = 1`); `loops_and_gcd.xd` in `14.5 ms`; `higher_order_fib.xd` (`F_16000`) in `8.0 ms`; `collatz_accel.xd` (`5 × 10^12` ticks) in `58.9 ms` |
| Pure-$\beta$ `pid_compile --opt`, `57`-PID & `--golf` parity | `.\target\release\pimp.exe pid-to-lid 19 --opt --json` | `PID 19`: `17 -> 9` nodes (`63 -> 37` BLC bits); `PID 640` (`$sub`): `45 -> 35` nodes; `100 %` bit-exact `Limb == Blind` across `57` PIDs before & after `--opt` / `--golf` |
| Machine-checked Lean `4.37.0` proofs | `.\scripts\verify_lean.ps1` | `leanprover/lean4:v4.37.0`: **`13` modules / `124` audited theorems** / `0` `sorry` / `0` custom axioms (`0` Mathlib) |

## Ecosystem Architecture

```text
┌─────────────────────────────────────────────────────────────────────────┐
│  Pimp-PLIM  (v0.6.0) — Unified .xd language & dual-engine compiler      │
│  github.com/bVidDa/Plim · EID / FID / PEID / PFID · pimp-rpc-1          │
│  FastDag/Tetrate · 0-open census · Compact loops · --opt · 13 Lean mods │
└───────────────────┬─────────────────────────────────┬───────────────────┘
                    │ depends on                      │ depends on
                    ▼                                 ▼
┌────────────────────────────────────┐  ┌─────────────────────────────────┐
│  Blind-TIPL  (v3.1.0)              │  │  Limb-TILC  (v1.1.0)            │
│  github.com/bVidDa/Blind           │  │  github.com/bVidDa/Limb         │
│  Bijective counter machines (PID)  │  │  Bijective pure-β λ-calc (LID)  │
│  PhaseAtlas · La Gran Tabla · ITS  │  │  BLC 4..=43 · Ω_λ · BB_λ · Golf │
│  GF(2)/MCM · MCP · WASM · Lean 4   │  │  limb-rpc-1 · 5 deps · Lean 4   │
└────────────────────────────────────┘  └────────────────┬────────────────┘
                                                         │ opt-in crate
                                                         │ (crates/limb-blind)
                                                         └─► Blind-TIPL
```

## 60 Seconds with Blind-TIPL + Limb-TILC + Pimp-PLIM

Clone the three sibling repositories into a shared parent directory, build `pimp-cli`, run compacted fused `.xd` loops, compile a Blind `PID` with `--opt`, run the `0`-open `1M` summary census or a fixed-PID `census-slice`, and run the 7-stage verification gate:

```powershell
# 1. Clone sibling repositories side by side
git clone https://github.com/bVidDa/Blind
git clone https://github.com/bVidDa/Limb
git clone https://github.com/bVidDa/Plim
cd Plim

# 2. Build the optimized CLI (clear RUSTC_WRAPPER on Windows if set)
$env:RUSTC_WRAPPER = ""
cargo build --release -p pimp-cli

# 3. Run compacted fused loops & Euclidean GCD (blind_calls = 1 on $fib_add_loop & $gcd)
.\target\release\pimp.exe run examples/loops_and_gcd.xd --stats

# 4. Compile Blind PID 19 to pure-beta Limb LID with --opt (17 -> 9 nodes)
.\target\release\pimp.exe pid-to-lid 19 --opt --json

# 5. Run O(1)-RAM 0-open 1M EID census and a fixed-PID PEID slice census
.\target\release\pimp.exe census-eid 0 1000000 --summary-only --json
.\target\release\pimp.exe census-slice --pids 1,19 0 500 --json

# 6. Run the full 7-stage gate (tests, clippy, wasm32, Python oracle, Lean 4.37.0)
.\scripts\verify_all.ps1
```

To switch root `Cargo.toml` between local sibling checkouts and pinned GitHub tags (`v3.1.0` / `v1.1.0`), run `.\scripts\switch_deps.ps1 -Mode github` or copy `.cargo/config.toml.example` to `.cargo/config.toml`.

## Workspace & Examples

- **`crates/pimp-codec`** (`wasm32`-clean): `eid-v1`, `fid-v1`, `peid-v1`, `pfid-v1` codecs, zero-alloc `u64` `eid_u64` & `O(1)` FID/PEID peeks, fixed-PID `PidSlice`, `EID <-> LID` interop, and pure-$\beta$ `PID/PEID/FID/PFID -> LID` compiler (`--opt` via `pid_compile_opt`).
- **`crates/pimp-eval`** (`wasm32`-clean): `FastDag` (`dag_fold`) + `SymNat::Tetrate` / `sym_nat_mod` + `O(1)` `pred`/`sub`, push-sieve/streaming/64k-seed census (`affine_stream`, `census_fast`, `census_eids_summary`, `census_peid_slice`), `0`-open `session_prove`, 5-pass `loop_compact` + nested/`if` `loop_nested`, native `church_blind`, and `prove_bridge` (`prove` + `--golf`).
- **`crates/pimp-xd`** (`wasm32`-clean core): strict JS-like `.xd` parser, unified `loop` compiler with auto-canonical register permutation, sandboxed relative `import`, and 3-tier `XdSession` (`runtime_helpers`).
- **`crates/pimp-cli`**: CLI (`decode-*`, `eid-to-lid`, `lid-to-eid`, `pid-to-lid [--opt] [--golf]`, `peid-to-lid [--opt] [--golf]`, `fid-to-lid`, `compile-pid`, `symbolic-lid`, `prove`, `eval-eid`, `census-eid [--summary-only] [--no-prove-open]`, `census-fid`, `census-peid`, `census-slice --pids ...`, `run`, `rpc`) and zero-dependency RFC-8259 JSON/NDJSON engine (`pimp-rpc-1`, `rpc_format.rs`).
- **`python/pimp/oracle.py`**: independent zero-float Python reference oracle for `eid-v1`, `fid-v1`, `peid-v1`, `pfid-v1`, and pure-$\beta$ evaluation.
- **`lean/Pimp/`**: `13` Lean `4.37.0` modules (`Gamma`, `Eid`, `Fid`, `Peid`, `Semantics`, `SymNat`, `DagFusion`, `Interop`, `PidCompile`, `LoopFuse`, `Affine`, `Format`, `Audit`) totaling `124` audited theorems (`lean-toolchain` pinned to `leanprover/lean4:v4.37.0`).
- **`examples/` (`9` scripts)**:
  - Pure Church & `.xd` fundamentals: `prelude.xd`, `arithmetic.xd`, `binomial_inverse.xd`, `counter_machine.xd`, `stern_brocot.xd`
  - Hybrid Blind + Pimp fusion & acceleration: `arithmetic_hybrid.xd`, `loops_and_gcd.xd`, `higher_order_fib.xd`, `collatz_accel.xd`

## For AI Agents

- Read [AGENTS.md](AGENTS.md) before modifying code for non-negotiable invariants, repository boundaries (`Plim` vs `Blind` vs `Limb`), and dependency switching (`scripts/switch_deps.ps1`, `.cargo/config.toml.example`).
- Use `pimp rpc` (`pimp-rpc-1`, `8` stateful NDJSON methods over `stdin`/`stdout`, harmonized with `limb-rpc-1`) as the machine-readable interface — see [docs/BRIDGE_CONTRACT.md](docs/BRIDGE_CONTRACT.md).
- Consult [docs/DEAD_ENDS.md](docs/DEAD_ENDS.md) before modifying `affine.rs`, `loop_fuse.rs`, or `dag.rs`, and run `.\scripts\verify_all.ps1` before concluding any change.

## Documentation & History

- [docs/FORMAT.md](docs/FORMAT.md) — Bijection specifications (`gamma`, `eid-v1`, `fid-v1`, `peid-v1`, `pfid-v1`), `EID <-> LID` interop, `PID -> LID` compilation, and golden vectors.
- [docs/SEMANTICS.md](docs/SEMANTICS.md) — Pure-$\beta$ + Church `Nat` semantics, `SymNat`/`Repeat` fusion, affine fast paths, unified `loop`, Blind Rules B1–B4, and `XdSession`.
- [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md) — 4-crate DAG, 3-tier execution and fusion pipeline, `Limb`/`Blind` integrations, and ecosystem responsibility boundaries.
- [docs/BENCHMARKS.md](docs/BENCHMARKS.md) — Reproducible CLI demonstrations, census runs, `pimp prove` certificates, and 4-suite `speed_parity` results.
- [docs/BRIDGE_CONTRACT.md](docs/BRIDGE_CONTRACT.md) — `pimp-rpc-1` NDJSON protocol (`8` methods), exact wire rules, `limb-rpc-1` harmonization, and CLI `--json` schemas.
- [docs/DEAD_ENDS.md](docs/DEAD_ENDS.md) — Documented failed optimizations and exact conditions required to reopen them.
- [CHANGELOG.md](CHANGELOG.md) — Version history from `v0.1.0` through `v0.6.0`.

## License

Dual-licensed under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE), at your option.
