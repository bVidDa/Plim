# Changelog

All notable changes to **Pimp-PLIM** (repository [`Plim`](https://github.com/bVidDa/Plim)) are documented in this file.
The four canonical bijections (`eid-v1`, `fid-v1`, `peid-v1`, `pfid-v1`) have remained wire-frozen since `v0.1.0`.

---

## [0.5.2] - 2026-12-17

### Changed
- Updated default `-Mode github` tags in `scripts/switch_deps.ps1` to `-BlindTag v3.0.2` and `-LimbTag v1.0.2`.
- Aligned all version references across `README.md`, `AGENTS.md`, `docs/`, and `scripts/verify_all.ps1` to `Pimp-PLIM v0.5.2`, `Blind-TIPL v3.0.2`, and `Limb-TILC v1.0.2`.
- Refreshed `Cargo.lock` against **`Blind-TIPL v3.0.2`** and **`Limb-TILC v1.0.2`**.

---

## [0.5.1] - 2026-12-16

### Fixed
- Made `scripts/verify_lean.ps1` and `scripts/verify_all.ps1` portable across Windows and Linux, removing the hardcoded developer `.elan` path in favor of `$HOME/.elan/toolchains/leanprover--lean4---v4.37.0/bin/lean[.exe]` with `PATH` fallback.
- Removed nonexistent PyPI package references (`pimp-plim`) from `README.md`, `AGENTS.md`, `CHANGELOG.md`, and docs (`Plim` is distributed as a Rust workspace + standalone `python/pimp/oracle.py`).
- Refreshed `Cargo.lock` against **`Blind-TIPL v3.0.1`** and **`Limb-TILC v1.0.1`**.

---

## [0.5.0] - 2026-12-16

### Changed
- Frozen final release **`Pimp-PLIM v0.5.0`** locked against **`Blind-TIPL v3.0.0`** and **`Limb-TILC v1.0.0`** (`Cargo.lock` refreshed, `0` manifest/clippy/`wasm32` warnings, `0` floats).
- Verified full 7-stage release gate (`scripts/verify_all.ps1`): `124/124` Rust tests, Python oracle + `204/204` cross-oracle parity, and Lean `4.37.0` (`9/9` modules, `71/71` audited theorems, `0` `sorry`, `0` custom axioms).
- Verified `scripts/switch_deps.ps1` clean round-trip (`-Mode github -BlindTag v3.0.0 -LimbTag v1.0.0` ↔ `-Mode local`).

---

## [0.5.0-rc2] — 2026-12-16

### Changed
- Rewrote `README.md` into a concise specification overview with the canonical ecosystem diagram (`Blind-TIPL v3.0.0`, `Limb-TILC v1.0.0`, `Pimp-PLIM v0.5.0`), 5 reproducible verification benchmarks, and a 60-second multi-repo quickstart.
- Updated `docs/BRIDGE_CONTRACT.md` to `v0.5.0-rc2` with canonical GitHub URLs (`https://github.com/bVidDa/{Blind,Limb,Plim}`) and verified `pimp-rpc-1` ↔ `limb-rpc-1` parity notes.
- Added dependency-switching workflow (`.cargo/config.toml.example`, `scripts/switch_deps.ps1`) for toggling sibling path dependencies vs GitHub overrides.

### Added
- `AGENTS.md` — operational guide covering sacred invariants, repository boundaries, dependency switching, and mandatory verification commands.
- `CHANGELOG.md` — structured release history from `v0.1.0` through `v0.5.0-rc2`.
- `docs/ARCHITECTURE.md` — 4-crate DAG, 3-tier `XdSession` execution and fusion pipeline, `Limb`/`Blind` integrations, and ecosystem responsibility table.
- `docs/DEAD_ENDS.md` — documented rejected optimizations (`affine.rs` $\eta$-shortcuts, post-Phase-2 `live_rows` in `loop_fuse.rs`, uncapped `DagEngine::to_expr`) with reproducible evidence and reopen conditions.

---

## [0.5.0-rc1] — 2026-12-16

### Changed
- Promoted workspace version to `0.5.0-rc1` in preparation for the `v0.5.0` release.
- Confirmed full 7-stage `scripts/verify_all.ps1` gate: `124/124` Rust tests passing (`0` failures), `39` `.rs` files (all `< 500` LOC, max `489` LOC), `0` floats (`f32`/`f64`) across `41` Rust/Python files, `0` clippy warnings, `wasm32-unknown-unknown` clean, Python oracle differential match on `0..50`, and Lean `4.37.0` (`9` modules / `71` audited theorems / `0` `sorry` / `0` custom axioms in `3.75 s`).

---

## [0.4.1] — 2026-12-15

### Changed
- Lazily cached a warm `limb_prove::tree::TreeProver` inside `EvalSession`, reused across `prove_expr_if_open` and `pimp rpc prove`.
- Delegated DAG unfolding in `crates/pimp-eval/src/limb_bridge.rs` to `limb_codec::dag_to_nodes`.
- Adopted `GolfResult::link_steps()` in `crates/pimp-eval/src/prove_bridge.rs`.
- Pinned root `lean-toolchain` to `leanprover/lean4:v4.37.0`, unifying the Lean toolchain across `Blind-TIPL`, `Limb-TILC`, and `Pimp-PLIM` (`9` modules / `71` audited theorems in `3.75 s`).

---

## [0.4.0] — 2026-12-14

### Added
- Direct `EvalSession::eval_lid` fast path for `eval(lid, mode="normal")` with zero `LID <-> EID` roundtrip, directly leveraging `limb-arith` affine shortcuts.
- Single-pass `PID -> LID` and `FID -> LID` compilation via `limb_codec::{encode, format_blc}` with zero redundant compilation.
- Configurable `GolfConfig` across CLI and RPC (`--metric nodes|blc|lid|rank`, `--max-steps`/`--steps`, `--max-nodes`/`--nodes`, `--au` / `enable_au`).
- Consistent `--json` output on `pimp pid-to-lid` and `pimp peid-to-lid` both with and without `--golf`.

### Changed
- Harmonized `pimp-rpc-1` with `limb-rpc-1`:
  - Unified error code `internal_error` (replacing `v0.3.0`'s `exec_error`).
  - Added `"project": "Pimp-PLIM"` and `"repository": "Plim"` to the `version` response.
  - Added dual budget parameter aliases (`max_steps`/`steps`, `max_nodes`/`nodes`, `max_work`/`work`) with the frozen `null`-alias fallback rule.

---

## [0.3.0] — 2026-12-12

### Added
- Multi-call first-order loop body fusion (`crates/pimp-eval/src/loop_fuse.rs`) with a 4-phase invariant-preserving scratch-draining epilogue plus `stop_var` and `StepSpec::Unbounded` on `FastBlindPlan`, fusing `$fib_add_loop(100)` and Euclidean `$gcd` into `blind_calls = 1` (`examples/loops_and_gcd.xd` in `15.8 ms`).
- Unified formal prover (`crates/pimp-eval/src/prove_bridge.rs`, `pimp prove`, 8th RPC method `prove`) bridging `limb_prove::tree::prove_tree` (`BlcVerify.lean`) and `blind_core::Pool::first_zero_until` + Lean 4 region theorem export (`19` `ProofAxiom` variants).
- Certified pure-$\beta$ `--golf` compression (`Limb::golf_tree` + `Links.lean`) and 4-suite `speed_parity` integration tests (`57` Blind PIDs with `100 %` bit-exact `Limb == Blind` parity, `>= 500` register checks, before & after `--golf`).
- `94` pure-$\beta$ (zero-$\eta$) affine progression rules (`crates/pimp-eval/src/affine.rs`) with zero-alloc `u64` `ChunkAcc` (`100,000` EIDs in `165.3 ms`, `1,000,000` EIDs in `2.06 s`).
- Formal Lean modules `lean/Pimp/Affine.lean` (`17` theorems) and `lean/Pimp/PidCompile.lean` (`10` theorems).
- `size_rank` and honest nullable `Option<u64>` (`mod_7`, `mod_1000`) on `SymbolicTowerResult`.

### Changed
- Enforced Sacred Invariant #5: `EvalStatus::Cycle` is never promoted to `EvalStatus::NonTerminating` without a formal certificate.
- Capped `DagEngine::to_expr` materialization at `self.max_work.min(8_192)` nodes while preserving exact `NormalForm` classification.
- Accounted exact early-stop step counts via `res.steps.to_biguint()` on Rule B3 and fused guarded `FastBlindPlan` runs.

---

## [0.2.0] — 2026-12-10

### Added
- Unified `.xd` `loop(e0, ...) [for (n)] [while (c)] { ... return ... }` construct with auto-canonical Blind register permutation and Blind Rules B3 (bounded guarded) & B4 (unbounded `while`).
- `XdSession` 3-tier dispatch, `FastBlindPlan` `RegionIr` fusion with 3-pass TIPL optimizer (`live_rows`, `coalesce_moves`, `cone_prune_flat`), and lazy `.xd -> PID` compilation (`compile-pid`).
- `Y`-safe `Limb` partial evaluation (`prepare_for_limb` / `restore_from_limb`) and canonical `PID / PEID / FID / PFID -> LID` pure-$\beta$ compiler (`$add` = `19` normal-form nodes).
- Persistent NDJSON RPC server (`pimp rpc`, `pimp-rpc-1`, zero-dependency RFC-8259 parser with `MAX_JSON_DEPTH = 64`), sandboxed relative `import`, and `wasm32-unknown-unknown` core crate support.

---

## [0.1.0] — 2026-12-08

### Added
- Frozen four exact, gapless bijections over $\mathbb{N}$: `eid-v1`, `fid-v1`, `peid-v1`, and `pfid-v1` (`GAMMA = 8`, zero floats, pure-$\beta$ without $\eta$).
- Initial 4-crate workspace (`pimp-codec`, `pimp-eval`, `pimp-xd`, `pimp-cli`), hash-consed `DagEngine` (`SymNat`, `Repeat` fusion), Blind Rules A/B1/B2 bridge, `EID <-> LID` interop, independent Python oracle (`python/pimp/oracle.py`), and core Lean 4 proof modules (`Gamma`, `Eid`, `Fid`, `Peid`, `Semantics`, `Format`, `Audit`).
