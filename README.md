# Pimp (`v0.1.0`)

**Pimp** is a canonical functional language designed to bridge the two computable universes of **Limb** (pure-$\beta$ $\lambda$-calculus, `LID`) and **Blind** (TIPL counter machines, `PID`) with:

- **Zero floating-point arithmetic (`0` floats)**
- **Zero built-in arithmetic operators**
- **Exact, gapless, duplicate-free bijections:**
  - `eid-v1`: $\mathbb{N} \leftrightarrow \mathsf{Expr}$ (`nuevo-lambda` + native Church-semantic `Nat`)
  - `fid-v1`: $\mathbb{N} \leftrightarrow \mathsf{Func}$ (`k` parameters, `s` sequential assignments, `m >= 1` outputs)
- **Pure-$\beta$ operational semantics** (no $\eta$-conversion) with native `BigUint` Church fast paths
- **`.xd` functional frontend** supporting curried definitions, function reuse with sharing, multi-assignment blocks, and multi-output returns

## Documentation

- [docs/FORMAT.md](docs/FORMAT.md) — Exact `eid-v1` and `fid-v1` bijection specifications and golden test vectors.
- [docs/SEMANTICS.md](docs/SEMANTICS.md) — Operational semantics, `.xd` syntax, and the `v0.2` Blind `cell`/Morton bridge contract.

## Workspace Layout

- `crates/pimp-codec` — Exact `BigUint` `eid-v1` & `fid-v1` encoder/decoder and canonical formatter (`wasm32`-clean).
- `crates/pimp-eval` — Pure-$\beta$ + native Church `Nat` evaluator, `FID` runner, and census engine (`wasm32`-clean).
- `crates/pimp-xd` — `.xd` parser, compiler to standalone `EID`/`FID`, and script interpreter.
- `crates/pimp-cli` — Command-line tool (`decode`, `encode`, `eval`, `run`, `census`).
- `python/pimp/oracle.py` — Independent literal Python reference implementation for cross-validation.
- `lean/Pimp/Format.lean` — Machine-checked Lean 4 proofs for `gamma` and `eid-v1` bijection laws.
