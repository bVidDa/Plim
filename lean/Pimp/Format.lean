import Pimp.Gamma
import Pimp.Eid
import Pimp.Fid
import Pimp.Peid

/-!
# Pimp Formal Codec Verification Entrypoint (`Pimp.Format`)

Aggregates all four Pimp Wave 1 (`v0.0.1`) codec bijection proof modules and prints the
exact axiom footprint of every main theorem so CI / `scripts/verify_lean.ps1` can enforce
zero `sorryAx` and zero custom axioms:
- `Pimp.Gamma`: Full general Elias-gamma bijection (`ℕ ↔ ℕ × ℕ`) and affine law.
- `Pimp.Eid`: Full general `eid-v1` node-header bijection across all 4 regimes (`more ∈ {false, true}` × `k < 8` / `k ≥ 8`), closed-form `EID (3 * c + 2) = Nat c`, and golden vectors `0..8`.
- `Pimp.Fid`: Full general `fid-v1` header bijection (`ℕ ↔ ℕ × ℕ × ℕ × ℕ`), `FID (8 * eid)` wrapper law, and golden vectors.
- `Pimp.Peid`: Full general `peid`/`pfid` PID-table delta-gap bijections, empty-table laws, and `PEID 1 = ([1], 0)`.
-/

#print axioms Pimp.Gamma.gammaDecode_gammaEncode
#print axioms Pimp.Gamma.gammaEncode_gammaDecode
#print axioms Pimp.Gamma.gammaEncode_affine
#print axioms Pimp.Gamma.gammaEncode_zero
#print axioms Pimp.Gamma.gammaDecode_even

#print axioms Pimp.Eid.decodeHead_encodeHead
#print axioms Pimp.Eid.encodeHead_decodeHead
#print axioms Pimp.Eid.decodeHead_valid
#print axioms Pimp.Eid.eid_nat_closed_form
#print axioms Pimp.Eid.decodeHead_nat_closed_form
#print axioms Pimp.Eid.golden_eid_0
#print axioms Pimp.Eid.golden_eid_1
#print axioms Pimp.Eid.golden_eid_2
#print axioms Pimp.Eid.golden_eid_3
#print axioms Pimp.Eid.golden_eid_4
#print axioms Pimp.Eid.golden_eid_5
#print axioms Pimp.Eid.golden_eid_6
#print axioms Pimp.Eid.golden_eid_7
#print axioms Pimp.Eid.golden_eid_8

#print axioms Pimp.Fid.decodeFidHeader_encodeFidHeader
#print axioms Pimp.Fid.encodeFidHeader_decodeFidHeader
#print axioms Pimp.Fid.fid_wrapper_law
#print axioms Pimp.Fid.golden_fid_0
#print axioms Pimp.Fid.golden_fid_1
#print axioms Pimp.Fid.golden_fid_2
#print axioms Pimp.Fid.golden_fid_4

#print axioms Pimp.Peid.decodePidTable_encodePidTable
#print axioms Pimp.Peid.encodePidTable_decodePidTable
#print axioms Pimp.Peid.decodePidTable_valid
#print axioms Pimp.Peid.peid_empty_law
#print axioms Pimp.Peid.decodePidTable_empty
#print axioms Pimp.Peid.peid_one_pid
#print axioms Pimp.Peid.decodePfidHeader_encodePfidHeader
#print axioms Pimp.Peid.encodePfidHeader_decodePfidHeader
