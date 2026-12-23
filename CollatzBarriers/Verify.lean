/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CollatzBarriers

/-!
# Verification Harness for `CollatzBarriers`

Prints the axiom dependencies of the `176` explicitly queried declarations in
`CollatzBarriers` (`99` public theorems — `79` compared + `20` library-only — + `77`
public definitions/inductives = `176` explicitly queried declarations, across `RecordOffsets`,
`TailCutoff`, `SelfCollision`, `SparseEdits`, `Thm1Transport`, `Thm1TransportExt`,
`Thm1Resolvent`, `Thm1AzumaClock`, `Thm5Bridge`, `Thm5BridgeExt`, `Thm5ConcreteSlices`,
`Thm11Reserves`, `Thm11DecimalTree`, `Thm14Obstructions`, and `OriginalReductions`).
Only Lean's standard three axioms (`propext`, `Classical.choice`, `Quot.sound`) are permitted —
zero `sorryAx`, zero `Lean.ofReduceBool`, zero custom axioms.

Generated and checked by AI systems.
-/

-- RecordOffsets (7 theorems)
#check @CollatzBarriers.affine_orbit_expansion
#print axioms CollatzBarriers.affine_orbit_expansion
#check @CollatzBarriers.geom_reverse_sum_le
#print axioms CollatzBarriers.geom_reverse_sum_le
#check @CollatzBarriers.record_time_geometric_offset_bound
#print axioms CollatzBarriers.record_time_geometric_offset_bound
#check @CollatzBarriers.record_fiber_power_bracket
#print axioms CollatzBarriers.record_fiber_power_bracket
#check @CollatzBarriers.record_fiber_exponent_gap_le_two
#print axioms CollatzBarriers.record_fiber_exponent_gap_le_two
#check @CollatzBarriers.record_fiber_start_interval_width
#print axioms CollatzBarriers.record_fiber_start_interval_width
#check @CollatzBarriers.passage_exponent_gt_one_bounds_minima
#print axioms CollatzBarriers.passage_exponent_gt_one_bounds_minima

-- TailCutoff (11 defs + 9 theorems)
#check @CollatzBarriers.binaryEntropy
#print axioms CollatzBarriers.binaryEntropy
#check @CollatzBarriers.decDigit
#print axioms CollatzBarriers.decDigit
#check @CollatzBarriers.decEvenChart
#print axioms CollatzBarriers.decEvenChart
#check @CollatzBarriers.decOddChart
#print axioms CollatzBarriers.decOddChart
#check @CollatzBarriers.barrierVec
#print axioms CollatzBarriers.barrierVec
#check @CollatzBarriers.barrierCeil10
#print axioms CollatzBarriers.barrierCeil10
#check @CollatzBarriers.barrierRNum
#print axioms CollatzBarriers.barrierRNum
#check @CollatzBarriers.barrierRDen
#print axioms CollatzBarriers.barrierRDen
#check @CollatzBarriers.decStationaryNum
#print axioms CollatzBarriers.decStationaryNum
#check @CollatzBarriers.decReverseKernel
#print axioms CollatzBarriers.decReverseKernel
#check @CollatzBarriers.decReversePathAdmissible
#print axioms CollatzBarriers.decReversePathAdmissible
#check @CollatzBarriers.binaryEntropy_strictAntiOn_half_one
#print axioms CollatzBarriers.binaryEntropy_strictAntiOn_half_one
#check @CollatzBarriers.classical_sigma_star_numeric_bounds
#print axioms CollatzBarriers.classical_sigma_star_numeric_bounds
#check @CollatzBarriers.decimal_barrier_t27_250_nat_ok
#print axioms CollatzBarriers.decimal_barrier_t27_250_nat_ok
#check @CollatzBarriers.decimal_perron_rows_and_scaled_log_R_bounds
#print axioms CollatzBarriers.decimal_perron_rows_and_scaled_log_R_bounds
#check @CollatzBarriers.decimal_reverse_kernel_stationary
#print axioms CollatzBarriers.decimal_reverse_kernel_stationary
#check @CollatzBarriers.classical_shell_rounding_certificates
#print axioms CollatzBarriers.classical_shell_rounding_certificates
#check @CollatzBarriers.avoidFive_exponent_vs_half_floor
#print axioms CollatzBarriers.avoidFive_exponent_vs_half_floor
#check @CollatzBarriers.halving_buffer_preserves_height
#print axioms CollatzBarriers.halving_buffer_preserves_height
#check @CollatzBarriers.sublinear_partner_height_cap
#print axioms CollatzBarriers.sublinear_partner_height_cap

-- SelfCollision (2 defs + 7 theorems)
#check @CollatzBarriers.fiberOf
#print axioms CollatzBarriers.fiberOf
#check @CollatzBarriers.collisionCount
#print axioms CollatzBarriers.collisionCount
#check @CollatzBarriers.sum_fiber_card_eq_card
#print axioms CollatzBarriers.sum_fiber_card_eq_card
#check @CollatzBarriers.self_collision_lower_bound
#print axioms CollatzBarriers.self_collision_lower_bound
#check @CollatzBarriers.cauchy_schwarz_two_window_bound
#print axioms CollatzBarriers.cauchy_schwarz_two_window_bound
#check @CollatzBarriers.cauchy_schwarz_sqrt_floor
#print axioms CollatzBarriers.cauchy_schwarz_sqrt_floor
#check @CollatzBarriers.cauchy_schwarz_exponent_half_floor
#print axioms CollatzBarriers.cauchy_schwarz_exponent_half_floor
#check @CollatzBarriers.holder_trivial_moment_no_improvement
#print axioms CollatzBarriers.holder_trivial_moment_no_improvement
#check @CollatzBarriers.third_moment_genuine_improvement_witness
#print axioms CollatzBarriers.third_moment_genuine_improvement_witness

-- SparseEdits (4 defs + 9 theorems)
#check @CollatzBarriers.T3
#print axioms CollatzBarriers.T3
#check @CollatzBarriers.T10
#print axioms CollatzBarriers.T10
#check @CollatzBarriers.spineT
#print axioms CollatzBarriers.spineT
#check @CollatzBarriers.spineS
#print axioms CollatzBarriers.spineS
#check @CollatzBarriers.spineT_ge_two
#print axioms CollatzBarriers.spineT_ge_two
#check @CollatzBarriers.spineS_properties
#print axioms CollatzBarriers.spineS_properties
#check @CollatzBarriers.no_odd_predecessor_mul_105
#print axioms CollatzBarriers.no_odd_predecessor_mul_105
#check @CollatzBarriers.spine_original_maps_contract
#print axioms CollatzBarriers.spine_original_maps_contract
#check @CollatzBarriers.exponent_one_tail_sum_le_six
#print axioms CollatzBarriers.exponent_one_tail_sum_le_six
#check @CollatzBarriers.finite_edit_preserves_high_minima
#print axioms CollatzBarriers.finite_edit_preserves_high_minima
#check @CollatzBarriers.decimal_53_pair_homogenization
#print axioms CollatzBarriers.decimal_53_pair_homogenization
#check @CollatzBarriers.peak_obstruction_ratio_ne_three_twentyfifths
#print axioms CollatzBarriers.peak_obstruction_ratio_ne_three_twentyfifths
#check @CollatzBarriers.classical_reserve_gamma_bracket
#print axioms CollatzBarriers.classical_reserve_gamma_bracket

-- Thm1Transport, Thm5Bridge, Thm11Reserves, Thm14Obstructions, OriginalReductions (27 defs/inductives + 26 theorems)
#check @CollatzBarriers.decAffineStep
#print axioms CollatzBarriers.decAffineStep
#check @CollatzBarriers.decAffineWordAux
#print axioms CollatzBarriers.decAffineWordAux
#check @CollatzBarriers.decAffineWord
#print axioms CollatzBarriers.decAffineWord
#check @CollatzBarriers.decLoopWordA
#print axioms CollatzBarriers.decLoopWordA
#check @CollatzBarriers.decLoopWordB
#print axioms CollatzBarriers.decLoopWordB
#check @CollatzBarriers.decLoopWord0
#print axioms CollatzBarriers.decLoopWord0
#check @CollatzBarriers.decLoopProd
#print axioms CollatzBarriers.decLoopProd
#check @CollatzBarriers.decLoopDelta
#print axioms CollatzBarriers.decLoopDelta
#check @CollatzBarriers.cap24FirstV
#print axioms CollatzBarriers.cap24FirstV
#check @CollatzBarriers.cap24NextH
#print axioms CollatzBarriers.cap24NextH
#check @CollatzBarriers.dirichletKernel
#print axioms CollatzBarriers.dirichletKernel
#check @CollatzBarriers.fejerKernel
#print axioms CollatzBarriers.fejerKernel
#check @CollatzBarriers.finDFT
#print axioms CollatzBarriers.finDFT
#check @CollatzBarriers.dyadicFejerCoeff
#print axioms CollatzBarriers.dyadicFejerCoeff
#check @CollatzBarriers.rationalShiftWeight
#print axioms CollatzBarriers.rationalShiftWeight
#check @CollatzBarriers.rationalShiftMajorant
#print axioms CollatzBarriers.rationalShiftMajorant
#check @CollatzBarriers.AFSym
#print axioms CollatzBarriers.AFSym
#check @CollatzBarriers.afStepVal
#print axioms CollatzBarriers.afStepVal
#check @CollatzBarriers.afDecodeBody
#print axioms CollatzBarriers.afDecodeBody
#check @CollatzBarriers.afMap
#print axioms CollatzBarriers.afMap
#check @CollatzBarriers.afIsBin
#print axioms CollatzBarriers.afIsBin
#check @CollatzBarriers.afIsTern
#print axioms CollatzBarriers.afIsTern
#check @CollatzBarriers.afCountBin
#print axioms CollatzBarriers.afCountBin
#check @CollatzBarriers.afCountTern
#print axioms CollatzBarriers.afCountTern
#check @CollatzBarriers.afBinTernInversions
#print axioms CollatzBarriers.afBinTernInversions
#check @CollatzBarriers.afCarryRules
#print axioms CollatzBarriers.afCarryRules
#check @CollatzBarriers.afLeadRules
#print axioms CollatzBarriers.afLeadRules
#check @CollatzBarriers.decimal_nine_step_nonalignment_loops
#print axioms CollatzBarriers.decimal_nine_step_nonalignment_loops
#check @CollatzBarriers.decimal_reverse_path_mass_exact
#print axioms CollatzBarriers.decimal_reverse_path_mass_exact
#check @CollatzBarriers.decimal_stationary_rates_and_log_R_bounds
#print axioms CollatzBarriers.decimal_stationary_rates_and_log_R_bounds
#check @CollatzBarriers.bridge_parameter_slacks_and_deadline
#print axioms CollatzBarriers.bridge_parameter_slacks_and_deadline
#check @CollatzBarriers.classical_14bit_tilt_bounds
#print axioms CollatzBarriers.classical_14bit_tilt_bounds
#check @CollatzBarriers.classical_cumulative_factor_lt_five
#print axioms CollatzBarriers.classical_cumulative_factor_lt_five
#check @CollatzBarriers.cap24_reserve_inequality_forces_zero_135_139
#print axioms CollatzBarriers.cap24_reserve_inequality_forces_zero_135_139
#check @CollatzBarriers.reserve_step_and_decimal_93_80
#print axioms CollatzBarriers.reserve_step_and_decimal_93_80
#check @CollatzBarriers.cyclic_nonneg_prefix_rotation
#print axioms CollatzBarriers.cyclic_nonneg_prefix_rotation
#check @CollatzBarriers.prob_dist_max_cell_ge_inv
#print axioms CollatzBarriers.prob_dist_max_cell_ge_inv
#check @CollatzBarriers.classical_entropy_conditioning_copy_constants
#print axioms CollatzBarriers.classical_entropy_conditioning_copy_constants
#check @CollatzBarriers.dyadic_fejer_dirichlet_majorant
#print axioms CollatzBarriers.dyadic_fejer_dirichlet_majorant
#check @CollatzBarriers.fejer_overlap_domination
#print axioms CollatzBarriers.fejer_overlap_domination
#check @CollatzBarriers.dyadic_fejer_coefficients
#print axioms CollatzBarriers.dyadic_fejer_coefficients
#check @CollatzBarriers.rational_shift_fejer_majorant
#print axioms CollatzBarriers.rational_shift_fejer_majorant
#check @CollatzBarriers.rational_shift_overlap_domination
#print axioms CollatzBarriers.rational_shift_overlap_domination
#check @CollatzBarriers.af_srs_faithful_and_s1_terminates
#print axioms CollatzBarriers.af_srs_faithful_and_s1_terminates
#check @CollatzBarriers.classical_prefactor_absorbed_beyond_2_pow_40
#print axioms CollatzBarriers.classical_prefactor_absorbed_beyond_2_pow_40
#check @CollatzBarriers.scale_tower_geometric_sums
#print axioms CollatzBarriers.scale_tower_geometric_sums
#check @CollatzBarriers.oscillation_step_from_defect_identity
#print axioms CollatzBarriers.oscillation_step_from_defect_identity
#check @CollatzBarriers.unrestricted_oscillation_gap
#print axioms CollatzBarriers.unrestricted_oscillation_gap
#check @CollatzBarriers.least_T3_exception_shape
#print axioms CollatzBarriers.least_T3_exception_shape
#check @CollatzBarriers.inverse_stem_first_entry_bound
#print axioms CollatzBarriers.inverse_stem_first_entry_bound
#check @CollatzBarriers.spine_dyadic_preimage_count
#print axioms CollatzBarriers.spine_dyadic_preimage_count
#check @CollatzBarriers.decimal_odd_successor_le_seven_halves
#print axioms CollatzBarriers.decimal_odd_successor_le_seven_halves
#check @CollatzBarriers.sparse_spine_diagonal_jump
#print axioms CollatzBarriers.sparse_spine_diagonal_jump

-- Structural core and finite-argument additions (16 defs + 7 theorems)
#check @CollatzBarriers.findSpineIndexAux
#print axioms CollatzBarriers.findSpineIndexAux
#check @CollatzBarriers.spineComparisonMap
#print axioms CollatzBarriers.spineComparisonMap
#check @CollatzBarriers.cap24LiftChild
#print axioms CollatzBarriers.cap24LiftChild
#check @CollatzBarriers.cap24LiftEligible
#print axioms CollatzBarriers.cap24LiftEligible
#check @CollatzBarriers.decStepChart
#print axioms CollatzBarriers.decStepChart
#check @CollatzBarriers.decWalkEnd
#print axioms CollatzBarriers.decWalkEnd
#check @CollatzBarriers.decWalkEdgeCount
#print axioms CollatzBarriers.decWalkEdgeCount
#check @CollatzBarriers.decTreeBit
#print axioms CollatzBarriers.decTreeBit
#check @CollatzBarriers.afDynRules
#print axioms CollatzBarriers.afDynRules
#check @CollatzBarriers.afAllRules
#print axioms CollatzBarriers.afAllRules
#check @CollatzBarriers.afStepBy
#print axioms CollatzBarriers.afStepBy
#check @CollatzBarriers.afIsDigit
#print axioms CollatzBarriers.afIsDigit
#check @CollatzBarriers.afWellFormed
#print axioms CollatzBarriers.afWellFormed
#check @CollatzBarriers.afBinDigitsAux
#print axioms CollatzBarriers.afBinDigitsAux
#check @CollatzBarriers.afBinDigits
#print axioms CollatzBarriers.afBinDigits
#check @CollatzBarriers.afBinWord
#print axioms CollatzBarriers.afBinWord
#check @CollatzBarriers.transport_landing_event_and_tower_bound
#print axioms CollatzBarriers.transport_landing_event_and_tower_bound
#check @CollatzBarriers.two_window_record_stopping_and_shell_sum
#print axioms CollatzBarriers.two_window_record_stopping_and_shell_sum
#check @CollatzBarriers.sparse_spine_edit_orbit_agreement
#print axioms CollatzBarriers.sparse_spine_edit_orbit_agreement
#check @CollatzBarriers.comparison_map_escaping_tail_le_six
#print axioms CollatzBarriers.comparison_map_escaping_tail_le_six
#check @CollatzBarriers.cap24_shared_lift_projection_forces_zero_135_139
#print axioms CollatzBarriers.cap24_shared_lift_projection_forces_zero_135_139
#check @CollatzBarriers.decimal_eulerian_walk_count_lower_bound
#print axioms CollatzBarriers.decimal_eulerian_walk_count_lower_bound
#check @CollatzBarriers.af_simulation_normalization_and_termination
#print axioms CollatzBarriers.af_simulation_normalization_and_termination

-- Complete conditional implications (11 defs + 9 theorems)
#check @CollatzBarriers.firstLanding
#print axioms CollatzBarriers.firstLanding
#check @CollatzBarriers.pushforwardProb
#print axioms CollatzBarriers.pushforwardProb
#check @CollatzBarriers.staysAbove
#print axioms CollatzBarriers.staysAbove
#check @CollatzBarriers.harmonicShellWeight
#print axioms CollatzBarriers.harmonicShellWeight
#check @CollatzBarriers.oddPartAux
#print axioms CollatzBarriers.oddPartAux
#check @CollatzBarriers.oddPart
#print axioms CollatzBarriers.oddPart
#check @CollatzBarriers.collatzOddAccel
#print axioms CollatzBarriers.collatzOddAccel
#check @CollatzBarriers.unrestrictedOp
#print axioms CollatzBarriers.unrestrictedOp
#check @CollatzBarriers.orbitMin
#print axioms CollatzBarriers.orbitMin
#check @CollatzBarriers.decWordSurplus
#print axioms CollatzBarriers.decWordSurplus
#check @CollatzBarriers.decWordProd
#print axioms CollatzBarriers.decWordProd
#check @CollatzBarriers.conditional_scale_tower_transfer
#print axioms CollatzBarriers.conditional_scale_tower_transfer
#check @CollatzBarriers.decimal_polylog_window_and_prime_fiber_reduction
#print axioms CollatzBarriers.decimal_polylog_window_and_prime_fiber_reduction
#check @CollatzBarriers.two_window_conditional_shell_transfer
#print axioms CollatzBarriers.two_window_conditional_shell_transfer
#check @CollatzBarriers.cap24_tree_count_from_row_inequalities
#print axioms CollatzBarriers.cap24_tree_count_from_row_inequalities
#check @CollatzBarriers.unrestricted_operator_ceiling
#print axioms CollatzBarriers.unrestricted_operator_ceiling
#check @CollatzBarriers.decimal_escape_first_moment_ge_93_80
#print axioms CollatzBarriers.decimal_escape_first_moment_ge_93_80
#check @CollatzBarriers.failed_stage_division_budget
#print axioms CollatzBarriers.failed_stage_division_budget
#check @CollatzBarriers.classical_symbolic_entropy_and_deadline_wall
#print axioms CollatzBarriers.classical_symbolic_entropy_and_deadline_wall
#check @CollatzBarriers.decimal_tilted_flow_to_words_and_deadline_wall
#print axioms CollatzBarriers.decimal_tilted_flow_to_words_and_deadline_wall

-- Full dynamical / fiber / conditional / unconditional hardening additions (8 theorems)
#check @CollatzBarriers.passage_exponent_gt_one_finite_attractor
#print axioms CollatzBarriers.passage_exponent_gt_one_finite_attractor
#check @CollatzBarriers.holder_fiber_moment_barrier_and_counterexample
#print axioms CollatzBarriers.holder_fiber_moment_barrier_and_counterexample
#check @CollatzBarriers.signed_shell_exceptional_count_and_record_stopping
#print axioms CollatzBarriers.signed_shell_exceptional_count_and_record_stopping
#check @CollatzBarriers.two_window_A12_concrete_record_step
#print axioms CollatzBarriers.two_window_A12_concrete_record_step
#check @CollatzBarriers.classical_reserve_first_entry_and_dyadic_moment_iff
#print axioms CollatzBarriers.classical_reserve_first_entry_and_dyadic_moment_iff
#check @CollatzBarriers.decimal_reserve_finite_attractor_iff
#print axioms CollatzBarriers.decimal_reserve_finite_attractor_iff
#check @CollatzBarriers.decimal_perron_tilt_to_words_and_deadline_wall
#print axioms CollatzBarriers.decimal_perron_tilt_to_words_and_deadline_wall
#check @CollatzBarriers.decimal_unconditional_perron_deadline_wall
#print axioms CollatzBarriers.decimal_unconditional_perron_deadline_wall

-- End-to-end reductions for Theorems 1, 5, and 11 (6 defs + 6 theorems)
#check @CollatzBarriers.decOddAccel
#print axioms CollatzBarriers.decOddAccel
#check @CollatzBarriers.T3Int
#print axioms CollatzBarriers.T3Int
#check @CollatzBarriers.T10Int
#print axioms CollatzBarriers.T10Int
#check @CollatzBarriers.binaryTiltEnt
#print axioms CollatzBarriers.binaryTiltEnt
#check @CollatzBarriers.T3OddCount
#print axioms CollatzBarriers.T3OddCount
#check @CollatzBarriers.T10PrimeExp
#print axioms CollatzBarriers.T10PrimeExp
#check @CollatzBarriers.thm1a_end_to_end_finite_scale_bound
#print axioms CollatzBarriers.thm1a_end_to_end_finite_scale_bound
#check @CollatzBarriers.thm1b_complete_conditional_transport
#print axioms CollatzBarriers.thm1b_complete_conditional_transport
#check @CollatzBarriers.thm1c_decimal_polylog_trajectory_and_clock
#print axioms CollatzBarriers.thm1c_decimal_polylog_trajectory_and_clock
#check @CollatzBarriers.thm5a_concrete_T3_T10_two_window_transfer
#print axioms CollatzBarriers.thm5a_concrete_T3_T10_two_window_transfer
#check @CollatzBarriers.thm5b_classical_shell_and_cumulative_reduction
#print axioms CollatzBarriers.thm5b_classical_shell_and_cumulative_reduction
#check @CollatzBarriers.decimal_tree_count_from_row_inequalities
#print axioms CollatzBarriers.decimal_tree_count_from_row_inequalities

-- Resolvent Theorem 1(a)-(b), unconditional Theorem 1(c), unified Theorem 1, and concrete Theorem 5(b) (11 theorems)
#check @CollatzBarriers.resolvent_test_vector_of_spectral_contraction
#print axioms CollatzBarriers.resolvent_test_vector_of_spectral_contraction
#check @CollatzBarriers.thm1a_resolvent_finite_scale_bound
#print axioms CollatzBarriers.thm1a_resolvent_finite_scale_bound
#check @CollatzBarriers.thm1b_positive_shell_conditional_transport
#print axioms CollatzBarriers.thm1b_positive_shell_conditional_transport
#check @CollatzBarriers.thm1b_signed_resolvent_conditional_transport
#print axioms CollatzBarriers.thm1b_signed_resolvent_conditional_transport
#check @CollatzBarriers.decimal_mod_residue_maximal_azuma
#print axioms CollatzBarriers.decimal_mod_residue_maximal_azuma
#check @CollatzBarriers.thm1c_unconditional_decimal_polylog_clock
#print axioms CollatzBarriers.thm1c_unconditional_decimal_polylog_clock
#check @CollatzBarriers.thm1_complete_transport
#print axioms CollatzBarriers.thm1_complete_transport
#check @CollatzBarriers.logb_3_2_bounds
#print axioms CollatzBarriers.logb_3_2_bounds
#check @CollatzBarriers.classical_one_window_badshell_bound
#print axioms CollatzBarriers.classical_one_window_badshell_bound
#check @CollatzBarriers.classical_high_product_tail_bound
#print axioms CollatzBarriers.classical_high_product_tail_bound
#check @CollatzBarriers.thm5b_concrete_slice_to_cumulative_composition
#print axioms CollatzBarriers.thm5b_concrete_slice_to_cumulative_composition
