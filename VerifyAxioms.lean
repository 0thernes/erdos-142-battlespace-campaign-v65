/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Unified Axiom Audit (`VerifyAxioms.lean`) for Battlespace Campaign v65.0:
Every single crown theorem across all four zero-Mathlib libraries
(`CampaignV65`, `Rankin60`, `Tower4c`, `CondCols`) MUST depend strictly on
a subset of `[propext, Classical.choice, Quot.sound]` — ZERO `sorryAx`,
ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, ZERO custom axioms.
-/

import CampaignV65
import Rankin60
import Tower4c
import CondCols

-- Track A: Behrend 4c World Record (C_4c < 2.505331884269847, RATE=12288, 32,768 bins)
#print axioms Tower4c.rate_order_proved
#print axioms Tower4c.scalar_constants_proved
#print axioms Tower4c.c4c_conversion_proved
#print axioms Tower4c.heights_valid
#print axioms Tower4c.all_4c_checks_proved

-- Track B: M01 Conditional-Columns LP World Record (A = 1.710815, 200000/742163 > 10000/37109)
#print axioms CondCols.threshold_and_signs_proved
#print axioms CondCols.high_label_proved
#print axioms CondCols.all_m01_gains_proved

-- Track C: Complete 37/37 Remaining Higher-k Rankin Sweep (k = 8, 9..21, 26..27, 44..64 -> 62/62 Total!)
#print axioms Rankin60.QRat.geom_tail_nat_bound
#print axioms Rankin60.K8Tightened.k8_weight_moment_identities
#print axioms Rankin60.K8Tightened.k8_lemma1_prefixes
#print axioms Rankin60.K8Tightened.k8_j4_excluded
#print axioms Rankin60.K8Tightened.k8_lemma4_sharp_markers
#print axioms Rankin60.K8Tightened.k8_tightened_parameters_certified
#print axioms Rankin60.K8Tightened.k8_strictly_beats_lewis_by_78_orders
#print axioms Rankin60.Tier4K9Paired.k9_paired_quartic_certified
#print axioms Rankin60.Tier4K10to13Paired.k10_paired_mod_shift_certified
#print axioms Rankin60.Tier4K10to13Paired.k11_paired_mod_shift_certified
#print axioms Rankin60.Tier4K10to13Paired.k12_paired_mod_shift_certified
#print axioms Rankin60.Tier4K10to13Paired.k13_paired_mod_shift_certified
#print axioms Rankin60.Tier4And5D4M3.k14_d4_m3_certified
#print axioms Rankin60.Tier4And5D4M3.k15_d4_m3_certified
#print axioms Rankin60.Tier4And5D4M3.k16_d4_m3_certified
#print axioms Rankin60.Tier4And5D4M3.k17_d4_m3_certified
#print axioms Rankin60.Tier4And5D4M3.k18_d4_m3_certified
#print axioms Rankin60.Tier4And5D4M3.k19_d4_m3_certified
#print axioms Rankin60.Tier4And5D4M3.k20_d4_m3_certified
#print axioms Rankin60.Tier4And5D4M3.k21_d4_m3_certified
#print axioms Rankin60.Tier5K26Fam0.fam0_all_59049_words_certified
#print axioms Rankin60.Tier5K26Fam1.fam1_all_59049_words_certified
#print axioms Rankin60.Tier5K26Fam2.fam2_all_59049_words_certified
#print axioms Rankin60.Tier5K26K27.k26_d8_mixed_certified
#print axioms Rankin60.Tier5K26K27.k26_m27_density_and_rankin
#print axioms Rankin60.Tier5K26K27.k27_separating_halfspace
#print axioms Rankin60.Tier5K26K27.k27_shifted_m3_certified
#print axioms Rankin60.Tier5K26K27.track4_k26_k27_complete
#print axioms Rankin60.Tier6K44.k44_stage2_certified
#print axioms Rankin60.Tier6K48.k48_stage2_certified
#print axioms Rankin60.Tier6K52.k52_stage2_certified
#print axioms Rankin60.Tier6K56.k56_stage2_certified
#print axioms Rankin60.Tier6K62AndBounds.k62_stage2_certified
#print axioms Rankin60.Tier6K62AndBounds.tier6_all_21_records_k44_to_64_beat_lewis
#print axioms Rankin60.MasterSweep60.all_37_remaining_lengths_strictly_beat_lewis

-- Track D: Campaign v65 Core Additive Combinatorics, Games, ILP, Gowers, Torsion & Extremals (327 theorems)
#print axioms CampaignV65.PaleyExtremals.exact_sarkozy_paley_new_primes_97_to_173
#print axioms CampaignV65.PaleyExtremals.exact_sarkozy_paley_all_18_primes_le_173
#print axioms CampaignV65.PaleyExtremals.c2_Z6_exact_eq_15
#print axioms CampaignV65.PaleyExtremals.erdos160_exact_h22_eq_4_and_h23_eq_5_and_ub35
#print axioms CampaignV65.PaleyExtremals.all_odd_prime_ag3_elliptic_paraboloid_cap
#print axioms CampaignV65.PaleyExtremals.ag3_sharp_caps_p7_p11_p13
#print axioms CampaignV65.PaleyExtremals.z8_2_proper4ap_lower_28
#print axioms CampaignV65.CompositeHeisenberg.fp_fermat_little
#print axioms CampaignV65.CompositeHeisenberg.slice_rank_diag_fp
#print axioms CampaignV65.CompositeHeisenberg.ellenberg_gijswijt_all_odd_prime_exact
#print axioms CampaignV65.CompositeHeisenberg.all_p_eg_base_ineq
#print axioms CampaignV65.CompositeHeisenberg.ellenberg_gijswijt_all_odd_prime_exp
#print axioms CampaignV65.CompositeHeisenberg.composite_mp_3ap_unconditional_exp_decay
#print axioms CampaignV65.CompositeHeisenberg.z2p_3ap_unconditional_exp_decay
#print axioms CampaignV65.CompositeHeisenberg.z2p_crt_proper_kap_fiber_reduction
#print axioms CampaignV65.CompositeHeisenberg.product_group_pq_kap_transfer
#print axioms CampaignV65.CompositeHeisenberg.heis_nonabelian_all_p
#print axioms CampaignV65.CompositeHeisenberg.heis3_center_coset_3ap_ub
#print axioms CampaignV65.CompositeHeisenberg.heis3_F5_bounds_25_to_50
#print axioms CampaignV65.CornersU3.walsh_character_orthogonality
#print axioms CampaignV65.CornersU3.parseval_f2
#print axioms CampaignV65.CornersU3.u2_walsh_peak_to_hyperplane_increment
#print axioms CampaignV65.CornersU3.bogolyubov_subspace_in_4A
#print axioms CampaignV65.CornersU3.c2_f2_universal_half_bound
#print axioms CampaignV65.CornersU3.c2_f2_exact_n1_and_n2
#print axioms CampaignV65.CornersU3.corner_count_le_box_norm
#print axioms CampaignV65.CornersU3.corners_f2_unconditional_box_norm_lb
#print axioms CampaignV65.CornersU3.boxNorm_to_structured_rectangle_discrepancy
#print axioms CampaignV65.CornersU3.gowers_monotonicity_all_s
#print axioms CampaignV65.CornersU3.gowers_U2_inverse_walsh_peak
#print axioms CampaignV65.CornersU3.u3_phase_graph_additive_energy_exact
#print axioms CampaignV65.CornersU3.u3_derivative_cocycle_forces_symmetric_bilinear
#print axioms CampaignV65.CornersU3.bent_quadratic_phase_all_even_n_separation
#print axioms CampaignV65.CornersU3.gowers_poly_phase_invariant_all_s_f2
#print axioms CampaignV65.CornersU3.gowers_poly_phase_maximal_all_s
#print axioms CampaignV65.CornersU3.monomPhase_bias_exact
#print axioms CampaignV65.GameAndMetrics.erdos_selfridge_breaker_first
#print axioms CampaignV65.GameAndMetrics.erdos_selfridge_maker_first
#print axioms CampaignV65.GameAndMetrics.erdos_selfridge_sharpness_maker_wins
#print axioms CampaignV65.GameAndMetrics.pairing_strategy_breaker_wins
#print axioms CampaignV65.GameAndMetrics.rankinAllM_finite_bound
#print axioms CampaignV65.GameAndMetrics.rankinAllM_asymptotic
#print axioms CampaignV65.GameAndMetrics.not_large_all_m
#print axioms CampaignV65.GameAndMetrics.ghost_window_all_m
#print axioms CampaignV65.GameAndMetrics.ghost_window_3_to_64
#print axioms CampaignV65.GameAndMetrics.ghost_window_3_to_16
#print axioms CampaignV65.GameAndMetrics.ghost_window_3_to_4096_kelley_meka
#print axioms CampaignV65.GameAndMetrics.saturation_double_counting_lb
#print axioms CampaignV65.GameAndMetrics.exact_saturation_s3_12_and_s4_12
#print axioms CampaignV65.GameAndMetrics.sumfree_card_le_ceil_half
#print axioms CampaignV65.GameAndMetrics.cameron_erdos_two_families_sumfree
#print axioms CampaignV65.GameAndMetrics.leeyang_zero_free_disk_sharp_tightness
#print axioms CampaignV65.GameAndMetrics.goutam_pal_ilp_binary_optimality_all_n_ge_9
#print axioms CampaignV65.GameAndMetrics.goutam_pal_sharpness_n8
#print axioms CampaignV65.GameAndMetrics.cyclic_sa1_3ap_4ap_dual_and_gap
#print axioms CampaignV65.GameAndMetrics.universal_primorial_divisor_cover
#print axioms CampaignV65.GameAndMetrics.periodic_lift_avoids_bounded_diff
#print axioms CampaignV65.GameAndMetrics.sharp_bounded_diff_periodic_lifts
