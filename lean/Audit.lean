import TernaryQuotients

/-!
Axiom audit: run `lake env lean Audit.lean`.  Every line must list only
`propext`, `Classical.choice` and `Quot.sound` (no `sorryAx`).
-/

open TernaryQuotients

-- Section 1
#print axioms range_of_mem_V
#print axioms MC_lower
#print axioms MC_upper
#print axioms MC_upper_bigO
#print axioms oscillation
#print axioms liminf_ratio_ge
#print axioms no_density
#print axioms mem_V_iff_low3_of_first_interval
#print axioms exists_short_witness_of_first_interval
#print axioms Mk_mem_F
#print axioms F_coprime_infinite
-- Section 2
#print axioms window
#print axioms balance_eq
#print axioms exists_state_carry_mem_D
-- Section 3
#print axioms two_mul_A
#print axioms cnt_first_interval
#print axioms card_first_interval
#print axioms cnt_V_add_F_eq
#print axioms MC_add_SF_envelope
#print axioms three_point_identity
#print axioms V_subset_H
#print axioms comparison_liminf
#print axioms comparison_liminf_two_pow
#print axioms ratioH_sub_tendsto
#print axioms ratioH_oscillation
-- Section 4
#print axioms carry_mem
#print axioms not_mem_V_of_predClosed
#print axioms cert_closed
#print axioms cert_mem
#print axioms cert_not_mem
#print axioms cert_ncard
#print axioms cert0_closed
#print axioms card_cert0
-- Section 5
#print axioms mem_Sigma3_iff_series
#print axioms path_of_identity
#print axioms exists_unique_root
#print axioms family_subsystem
#print axioms family_theta
#print axioms Mk_mem_H_diff_V
#print axioms dimH_of_witness
#print axioms pow_mul_Mk_mem
#print axioms pow_mul_Mk_injective
#print axioms LC_asymptotic
-- Section 6
#print axioms X_pow_dvd_sub
#print axioms universal_eq_G
#print axioms types_classification
#print axioms local_family
-- Section 7
#print axioms potential_certificate
#print axioms rep_289
#print axioms rep_289_universal
#print axioms no_local_289
-- Section 8
#print axioms liminf_ratio_le
#print axioms limsup_ratio_le
#print axioms limits_of_S_small
