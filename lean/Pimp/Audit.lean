import Pimp.Gamma
import Pimp.Eid
import Pimp.Fid
import Pimp.Peid
import Pimp.Interop
import Pimp.Format
import Pimp.SymNat
import Pimp.Semantics
import Pimp.DagFusion
import Pimp.PidCompile
import Pimp.LoopFuse
import Pimp.Affine

/-!
# Pimp Full Formal Verification Axiom Audit (`Pimp.Audit`)

Aggregates all twelve Pimp formal proof modules (`Gamma`, `Eid`, `Fid`, `Peid`, `Interop`, `Format`,
`SymNat`, `Semantics`, `DagFusion`, `PidCompile`, `LoopFuse`, `Affine`) and runs `#print axioms`
on every flagship theorem so `scripts/verify_lean.ps1` and CI enforce zero `sorryAx` and zero
custom/non-core axioms across the entire proof suite.
-/

-- Pimp.Gamma: Elias-gamma bijection (ℕ ↔ ℕ × ℕ) and affine laws
#print axioms Pimp.Gamma.gammaDecode_gammaEncode
#print axioms Pimp.Gamma.gammaEncode_gammaDecode
#print axioms Pimp.Gamma.gammaEncode_affine
#print axioms Pimp.Gamma.gammaEncode_zero
#print axioms Pimp.Gamma.gammaDecode_even

-- Pimp.Eid: eid-v1 node-header bijection across all 4 regimes, Nat closed form, golden vectors,
-- unpacked Nat lanes, packed App/Nat pairs, and 6561-period 50% single-node Nat density partition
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
#print axioms Pimp.Eid.eid_unpacked_nat_lane
#print axioms Pimp.Eid.eid_packed_app_nat_pair
#print axioms Pimp.Eid.eid_period_partition_6561
#print axioms Pimp.Eid.eid_single_node_nat_density_50pct

-- Pimp.Fid: fid-v1 header bijection, wrapper law, golden vectors
#print axioms Pimp.Fid.decodeFidHeader_encodeFidHeader
#print axioms Pimp.Fid.encodeFidHeader_decodeFidHeader
#print axioms Pimp.Fid.fid_wrapper_law
#print axioms Pimp.Fid.golden_fid_0
#print axioms Pimp.Fid.golden_fid_1
#print axioms Pimp.Fid.golden_fid_2
#print axioms Pimp.Fid.golden_fid_4

-- Pimp.Peid: peid/pfid PID-table delta-gap bijections, empty-table laws, PEID 1, affine slices
#print axioms Pimp.Peid.decodePidTable_encodePidTable
#print axioms Pimp.Peid.encodePidTable_decodePidTable
#print axioms Pimp.Peid.decodePidTable_valid
#print axioms Pimp.Peid.peid_empty_law
#print axioms Pimp.Peid.decodePidTable_empty
#print axioms Pimp.Peid.peid_one_pid
#print axioms Pimp.Peid.decodePfidHeader_encodePfidHeader
#print axioms Pimp.Peid.encodePfidHeader_decodePfidHeader
#print axioms Pimp.Peid.peid_affine_slice
#print axioms Pimp.Peid.pidTableStride_pos
#print axioms Pimp.Peid.pidTableStride_pow2
#print axioms Pimp.Peid.pfid_affine_slice

-- Pimp.Interop: EID >= LID Universal Domination Law & golden comparisons
#print axioms Pimp.Interop.encodeHeadLid_le_encodeHead
#print axioms Pimp.Interop.eid_ge_lid_general
#print axioms Pimp.Interop.eid_ge_lid
#print axioms Pimp.Interop.lid_lt_eid_K
#print axioms Pimp.Interop.lid_eq_eid_I
#print axioms Pimp.Interop.lid_eq_eid_II

-- Pimp.SymNat: zero-Mathlib Euler totient, non-coprime generalized power-tower mod, tetration & SymExpr
#print axioms Pimp.SymNat.perm_of_nodup_subset_len
#print axioms Pimp.SymNat.totient_pos
#print axioms Pimp.SymNat.totient_lt
#print axioms Pimp.SymNat.euler_coprime
#print axioms Pimp.SymNat.totient_mul_coprime
#print axioms Pimp.SymNat.totient_prime_pow
#print axioms Pimp.SymNat.le_totient_prime_pow
#print axioms Pimp.SymNat.pow_mod_general
#print axioms Pimp.SymNat.tetrate_stabilize
#print axioms Pimp.SymNat.boundedEval_spec
#print axioms Pimp.SymNat.evalMod_sound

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

-- Pimp.DagFusion: pure-beta (zero-eta) DAG fusion, Kleene pred, and total Church tetration
#print axioms Pimp.DagFusion.eta_num_beta
#print axioms Pimp.DagFusion.nat_eta_nat_sound
#print axioms Pimp.DagFusion.repeat_k_sound
#print axioms Pimp.DagFusion.kleene_pred_iter_general
#print axioms Pimp.DagFusion.kleene_pred_apply_general
#print axioms Pimp.DagFusion.tetrate_church_sound
#print axioms Pimp.DagFusion.tetrate_church_total_sound

-- Pimp.PidCompile: canonical PID → LID pure-beta combinators, CPS & guarded bounded call soundness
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
#print axioms Pimp.PidCompile.guardedStep_sound_zero
#print axioms Pimp.PidCompile.guardedStep_sound_pos
#print axioms Pimp.PidCompile.blind_call_guarded_sound
#print axioms Pimp.PidCompile.blind_call_guarded_counter_invariant

-- Pimp.LoopFuse: 4-phase TIPL register loop fusion simulation, drain & acyclic tmp elision
#print axioms Pimp.LoopFuse.fused_single_pass_sim
#print axioms Pimp.LoopFuse.fused_iter_sim
#print axioms Pimp.LoopFuse.fused_bounded_guard_sim
#print axioms Pimp.LoopFuse.fused_firstZeroAt_iff
#print axioms Pimp.LoopFuse.fused_never_zero_iff
#print axioms Pimp.LoopFuse.drainList_elide_zero
#print axioms Pimp.LoopFuse.drain_elision_sound
#print axioms Pimp.LoopFuse.acyclic_tmp_elision_sound

-- Pimp.Affine: pure-beta affine census soundness, prefix laws, redirects & bucket completeness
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
#print axioms Pimp.Affine.encodeHead_affine
#print axioms Pimp.Affine.encodePrefix_affine
#print axioms Pimp.Affine.affine_from_two_points
#print axioms Pimp.Affine.wrapLams_false_closed_form
#print axioms Pimp.Affine.lam1_packed_iff
#print axioms Pimp.Affine.redirect_lam1_sound
#print axioms Pimp.Affine.redirect_lam2_sound
#print axioms Pimp.Affine.affine_intersect_iff
#print axioms Pimp.Affine.affine_bucket_complete
