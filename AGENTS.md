# Operational Guide for AI Agents (`Pimp-PLIM` / `Plim`)

This file defines the mandatory invariants, repository boundaries, dependency workflow, and verification gates for agents working in **`Plim`** (`https://github.com/bVidDa/Plim`, release `v0.6.0`).

---

## 1. Sacred Invariants (Non-Negotiable)

1. **Zero floating-point arithmetic (`0` floats):** Never introduce `f32`, `f64`, or float parsing/serialization anywhere in `crates/` or `python/` (verified at `0` occurrences across `64` Rust/Python files). Use `u64`, `usize`, `BigUint`, or `SymNat`.
2. **Pure-$\beta$ semantics without $\eta$-conversion:** Every evaluator, `affine.rs` rule, `PID -> LID` compiler, and `--golf` compressor must preserve exact $\beta$-equivalence without $\eta$. `I = λv0. v0` and `Nat(1) = λv0. λv1. v0 v1` are distinct $\beta$-normal forms (`Pimp.Semantics.id_ne_one`). Never add `Nat(1) T -> T` shortcuts.
3. **Sacred Invariant #5 (Honest Divergence):** `EvalStatus::Cycle` (uncertified runtime cycle detected by `EvalSession::eval_expr_fast` or `DagEngine`) must **never** be promoted to `EvalStatus::NonTerminating` without a formal certificate from `EvalSession::prove_expr_if_open` / `limb_prove::tree::prove_tree` (`BlcVerify.lean`) or Blind's `Pool::first_zero_until` returning `StopResult::Never` (Rule B4).
4. **Frozen bijections (`v0.1.0`):** `eid-v1`, `fid-v1`, `peid-v1`, and `pfid-v1` are wire-frozen since `v0.1.0`. All new `.xd` surface constructs or fusion passes must lower to existing canonical IDs without breaking roundtrips or golden vectors.
5. **Code size, lint, and `wasm32` hygiene:**
   - Keep every `.rs` file `< 500` LOC (currently `62` `.rs` files, max `486` LOC; absolute hard cap `< 1,000` LOC).
   - Zero `clippy` warnings under `--all-targets -- -D warnings`.
   - Keep `pimp-codec`, `pimp-eval`, and `pimp-xd` compiling cleanly for `wasm32-unknown-unknown` (guard `rayon` and filesystem `import` behind `cfg(not(target_arch = "wasm32"))`).
6. **Lean `4.37.0` soundness:** `lean-toolchain` is pinned to `leanprover/lean4:v4.37.0` (unified with `Blind-TIPL` and `Limb-TILC`). All `13` modules / `124` audited theorems must compile with `0` warnings, `0` `sorry`, and `0` custom axioms.

---

## 2. Repository Boundaries

Do **not** modify sibling repositories during `Plim` tasks. Route changes to the owning repository:

| Repository | Package / Version | Owns | Never Do From `Plim` |
|---|---|---|---|
| [`Plim`](https://github.com/bVidDa/Plim) | **`Pimp-PLIM`** (`v0.6.0`) | `eid-v1`/`fid-v1`/`peid-v1`/`pfid-v1` codecs (`eid_u64`, `slice`), `.xd` parser & compacted `loop` compiler, `XdSession`, `FastDag`/`SymNat::Tetrate`, `FastBlindPlan` / `loop_fuse` / `loop_compact` / `loop_nested`, `church_blind`, `PID/PEID/FID/PFID -> LID` (`--opt`), `pimp-cli` / `pimp-rpc-1`, `python/pimp/oracle.py`, `lean/Pimp/` | Do not duplicate Blind TIPL solvers or Limb BLC reducers inside `Plim` |
| [`Blind`](https://github.com/bVidDa/Blind) | **`Blind-TIPL`** (`v3.0.2`) | Bijective counter machines (`PID`), `RegionIr`, `PhaseAtlas`, `Pool::evaluate`, `first_zero_until`, `prove_never_region_certificate`, Lean 4 region exporter | Never edit `../Blind` files |
| [`Limb`](https://github.com/bVidDa/Limb) | **`Limb-TILC`** (`v1.0.2`) | Bijective pure-$\beta$ $\lambda$-calculus (`LID`), `limb-codec`, `limb-eval`, `limb-arith`, `limb-prove` (`TreeProver`, `BlcVerify.lean`, `golf_tree`, `Links.lean`), `limb-rpc-1` | Never edit `../Limb` files |

---

## 3. Dependencies & Switching

- **Default local development:** Root `Cargo.toml` uses relative sibling path dependencies (`path = "../Blind/crates/..."` for `4` Blind crates and `path = "../Limb/crates/..."` for `4` Limb crates).
- **Switching between local paths and pinned GitHub tags:**
  - `.\scripts\switch_deps.ps1 -Mode github -BlindTag v3.0.2 -LimbTag v1.0.2` rewrites only the `8` `blind-*`/`limb-*` entries in `[workspace.dependencies]` to pinned GitHub tags.
  - `.\scripts\switch_deps.ps1 -Mode local` restores relative sibling paths.
  - When `Cargo.toml` points to GitHub, copy `.cargo/config.toml.example` to `.cargo/config.toml` (gitignored) to apply `[patch."https://github.com/bVidDa/{Blind,Limb}"]` against local sibling checkouts without editing `Cargo.toml`. Never commit `.cargo/config.toml`.

---

## 4. Machine-Readable Interface & Known Dead Ends

- **NDJSON RPC (`pimp rpc`):** Persistent `pimp-rpc-1` server over `stdin`/`stdout` (`8` methods: `ping`, `version`, `codec`, `eval`, `run`, `census` including `summary_only`/`peid_slice`/`non_terminating`, `compile_pid` including `opt`, `prove`), harmonized with `limb-rpc-1` (`internal_error`, dual `max_*` / short budget aliases with frozen `null`-alias fallback). Full contract in [docs/BRIDGE_CONTRACT.md](docs/BRIDGE_CONTRACT.md).
- **Avoid repeating rejected ideas:** Read [docs/DEAD_ENDS.md](docs/DEAD_ENDS.md) before touching `affine.rs`, `loop_fuse.rs` Phase 2 drains, or `DagEngine::to_expr` limits.

---

## 5. Mandatory Verification Commands (Windows PowerShell 5.1)

Always clear `RUSTC_WRAPPER` before running `cargo` so external build wrappers cannot break compilation:

```powershell
# Full 7-stage verification gate (required before finishing any code or proof task):
#   1. Zero-float audit (crates/ & python/)
#   2. cargo test --workspace (153/153 tests)
#   3. cargo clippy --workspace --all-targets -- -D warnings
#   4. cargo check -p pimp-codec -p pimp-eval -p pimp-xd --target wasm32-unknown-unknown
#   5. python python/pimp/oracle.py
#   6. Rust CLI vs Python oracle differential cross-check (EID/FID/PEID/PFID 0..50)
#   7. Lean 4.37.0 verification (13 modules / 124 theorems / 0 sorry / 0 custom axioms)
.\scripts\verify_all.ps1

# Standalone Lean 4.37.0 proof & axiom audit (13 modules / 124 theorems):
.\scripts\verify_lean.ps1

# Targeted release parity suite (Limb, Blind, 57-PID PID->LID, pre/post --golf):
$env:RUSTC_WRAPPER = ""
cargo test -p pimp-eval --test speed_parity --release

# Interactive / scripted NDJSON RPC check:
$env:RUSTC_WRAPPER = ""
'{"id":1,"method":"version"}' | cargo run --quiet -p pimp-cli -- rpc
```
