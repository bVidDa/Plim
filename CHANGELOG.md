# Changelog

All notable changes to **Pimp-PLIM** (repository [`Plim`](https://github.com/bVidDa/Plim)) are documented in this file.
The four canonical bijections (`eid-v1`, `fid-v1`, `peid-v1`, `pfid-v1`) have remained wire-frozen since `v0.1.0`.

---

## [0.6.0] - 2026-12-17

### Added
- **Block 1 — `FastDag`, `SymNat::Tetrate`, `O(1)` `pred`/`sub` & Codec Fast Paths:**
  - Zero-alloc `u64` `encode_eid_u64` / `decode_eid_u64_fast` (`crates/pimp-codec/src/eid_u64.rs`), `O(1)` non-OOM `peek_fid_u64` / `peek_peid_u64` / `peek_peid_eid_u64` for `2^r - 1` edge cases, and exact fixed-PID affine slice `PidSlice` (`crates/pimp-codec/src/slice.rs`).
  - `SymNat::Tetrate` + `SymOp::Sub` (`sym_nat.rs`) and DAG-memoized non-coprime Euler totient modular arithmetic (`sym_nat_mod.rs`, thread-local `PHI_CACHE`, `wasm32`-clean).
  - `FastDag` (`dag.rs`, `dag_fold.rs`) backed by `rustc-hash` (`FxHashMap`), flat `Vec<CacheEntry>` caches, `DagNode::DropLam`, `O(1)` Church tetration, Kleene `pred`, whole-`Pred` `sub(A, B)`, and CPS pair-shift folding, plus `Repeat(k, Lam)` soundness fixes and pure-$\beta$ zero-$\eta$ `λv0. m v0` folding.
- **Block 2 — `0` Open in `1M` EIDs, Push-Sieve Census, `--summary-only` & `census-slice`:**
  - Auto-derived exception-free 1-step structural affine rules, `16,384`-slot pure-addition push-sieve, streaming `u64` compositional fast path, and lazy `65,536`-entry 16-byte `SeedEntry` table (`affine_stream.rs`, `census_fast.rs`).
  - `0`-open prover escalation (`session_prove.rs` with `balanced_binary_node_guard` and `decode_church`), reducing `EID 0..1,000,000` to **`0` open** (`999,752` normal forms, `248` cycles including `10` formally certified `non_terminating`, `0` limits) in **`380 ms`** full (`~2.63M EIDs/s`) and **`195 ms`** `--summary-only` (`~5.12M EIDs/s`, `O(1)` RAM).
  - Added `CensusReport::non_terminating` (certified subset of `cycles`), `census_eids_summary` (`--summary-only` / RPC `summary_only`), `census_eids_opts` (`--no-prove-open` / RPC `prove_open` for fast `10M+` range scans), and `census_peid_slice` (`pimp census-slice --pids ...` / RPC `census` `kind: "peid_slice"`).
- **Block 3 — Loop Width Compaction, Nested/`if` Loops, Native `church_blind` & `pid_compile --opt`:**
  - 5-pass loop width compaction + `Blind v3.1.0` post-compaction (`loop_compact.rs`, `loop_fuse.rs`): `$fib_add_loop` shrinks from `7` to **`3` registers** (`3` ops) and Euclidean `$gcd` shrinks from `17` to **`9` registers** (`18` ops).
  - Nested `loop` and 1-tick `if` (`for (1) while (cond)`) fusion (`loop_nested.rs`, up to depth `4`), surgical Tier-0B loop-call dispatch (`runtime_helpers.rs`), native pure-$\beta$ `church_blind` evaluator (`crates/pimp-eval/src/church_blind/`), `ExpandLimit` symbolic escalation (`eval_closed_symbol_with_engine`), and cached `PhaseAtlas` `pool.prove_never`.
  - Pure-$\beta$ (zero-$\eta$) `pid_compile --opt` (`pid_compile_opt.rs`, `bridged_compile.rs`, CLI `--opt`, RPC `compile_pid` `"opt": bool`, composable with `--golf`): `PID 19` drops `17 -> 9` packed nodes (`63 -> 37` BLC bits), `PID 640` (`$sub`) drops `45 -> 35` nodes, while keeping default (`opt = false`) byte-for-byte identical.
  - Extracted shared JSON formatters into `crates/pimp-cli/src/rpc_format.rs` and added `crates/pimp-cli/tests/v06_cli.rs`.
- **Block 4 — Lean `4.37.0` Proof Expansion (`13` Modules / `124` Audited Theorems):**
  - Added `Pimp.SymNat`, `Pimp.LoopFuse`, `Pimp.DagFusion`, and `Pimp.Interop` and extended `Affine`, `Eid`, `Peid`, `PidCompile`, and `Audit` (`9 -> 13` modules, `71 -> 124` audited theorems, `0` `sorry`, `0` custom axioms, `0` Mathlib).
- **Ecosystem Alignment (`Blind-TIPL v3.1.0` & `Limb-TILC v1.1.0`):**
  - Covered `ProofAxiom::HierSinkProjected` and `ProofAxiom::HierBackwardBasin` in `prove_bridge.rs`, added `[profile.fast-test]` in `Cargo.toml`, updated `scripts/switch_deps.ps1` defaults to `v3.1.0` / `v1.1.0`, and refreshed `Cargo.lock`.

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
