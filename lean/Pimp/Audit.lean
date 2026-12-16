import Pimp.Gamma
import Pimp.Eid
import Pimp.Fid
import Pimp.Peid
import Pimp.Semantics
import Pimp.PidCompile
import Pimp.Affine

/-!
# Pimp Full Formal Verification Axiom Audit (`Pimp.Audit`)

Aggregates all seven Pimp formal proof modules (`Gamma`, `Eid`, `Fid`, `Peid`, `Semantics`,
`PidCompile`, `Affine`) and runs `#print axioms` on every flagship theorem so `scripts/verify_lean.ps1`
enforces zero `sorryAx` and zero custom/non-core axioms across the entire proof suite.
-/

-- Pimp.Gamma: Elias-gamma bijection (ℕ ↔ ℕ × ℕ) and affine laws
#print axioms Pimp.Gamma.gammaDecode_gammaEncode
#print axioms Pimp.Gamma.gammaEncode_gammaDecode
#print axioms Pimp.Gamma.gammaEncode_affine
#print axioms Pimp.Gamma.gammaEncode_zero
#print axioms Pimp.Gamma.gammaDecode_even

-- Pimp.Eid: eid-v1 node-header bijection across all 4 regimes, Nat closed form, golden vectors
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

-- Pimp.Fid: fid-v1 header bijection, wrapper law, golden vectors
#print axioms Pimp.Fid.decodeFidHeader_encodeFidHeader
#print axioms Pimp.Fid.encodeFidHeader_decodeFidHeader
#print axioms Pimp.Fid.fid_wrapper_law
#print axioms Pimp.Fid.golden_fid_0
#print axioms Pimp.Fid.golden_fid_1
#print axioms Pimp.Fid.golden_fid_2
#print axioms Pimp.Fid.golden_fid_4

-- Pimp.Peid: peid/pfid PID-table delta-gap bijections, empty-table laws, PEID 1
#print axioms Pimp.Peid.decodePidTable_encodePidTable
#print axioms Pimp.Peid.encodePidTable_decodePidTable
#print axioms Pimp.Peid.decodePidTable_valid
#print axioms Pimp.Peid.peid_empty_law
#print axioms Pimp.Peid.decodePidTable_empty
#print axioms Pimp.Peid.peid_one_pid
#print axioms Pimp.Peid.decodePfidHeader_encodePfidHeader
#print axioms Pimp.Peid.encodePfidHeader_decodePfidHeader

-- Pimp.Semantics: pure-beta Church numeral fast-path soundness & Repeat fusion
#print axioms Pimp.Semantics.zero_apply_eq_id
#print axioms Pimp.Semantics.id_ne_one
#print axioms Pimp.Semantics.normal_I
#print axioms Pimp.Semantics.church_normal
#print axioms Pimp.Semantics.church_apply
#print axioms Pimp.Semantics.church_add_sound
#print axioms Pimp.Semantics.church_mul_sound
#print axioms Pimp.Semantics.church_exp_sound
#print axioms Pimp.Semantics.repeat_compose_sound
#print axioms Pimp.Semantics.nat_const_lam_sound

-- Pimp.PidCompile: canonical PID → LID pure-beta combinators & CPS soundness
#print axioms Pimp.PidCompile.church_succ_sound
#print axioms Pimp.PidCompile.church_is_pos_zero
#print axioms Pimp.PidCompile.church_is_pos_succ
#print axioms Pimp.PidCompile.church_and_sound
#print axioms Pimp.PidCompile.church_pred_sound
#print axioms Pimp.PidCompile.church_sub_sound
#print axioms Pimp.PidCompile.delta_min_identities
#print axioms Pimp.PidCompile.church_tuple3_select
#print axioms Pimp.PidCompile.blind_add_pid_sound
#print axioms Pimp.PidCompile.blind_call_unguarded_sound

-- Pimp.Affine: pure-beta affine census soundness & eid-v1 affine progressions/inverses
#print axioms Pimp.Affine.beta_id_apply
#print axioms Pimp.Affine.beta_ii_apply
#print axioms Pimp.Affine.beta_zero_apply_any
#print axioms Pimp.Affine.beta_k_apply
#print axioms Pimp.Affine.beta_lam_zero_apply
#print axioms Pimp.Affine.eid_app_left_I_affine
#print axioms Pimp.Affine.decodeHead_app_left_I_root
#print axioms Pimp.Affine.decodeHead_app_left_I_child
#print axioms Pimp.Affine.decode_app_left_I_affine
#print axioms Pimp.Affine.eid_app_left_zero_affine
#print axioms Pimp.Affine.decodeHead_app_left_zero_root
#print axioms Pimp.Affine.decodeHead_app_left_zero_child
#print axioms Pimp.Affine.decode_app_left_zero_affine
#print axioms Pimp.Affine.eid_lam_app_left_zero_affine
#print axioms Pimp.Affine.decodeHead_lam_app_left_zero_root
#print axioms Pimp.Affine.decodeHead_lam_app_left_zero_child
#print axioms Pimp.Affine.decode_lam_app_left_zero_affine
