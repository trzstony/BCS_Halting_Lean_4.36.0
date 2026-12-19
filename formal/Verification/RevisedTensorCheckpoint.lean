import Papers.LowTotalDegree.RevisedTensor.AverageEffects
import Papers.LowTotalDegree.RevisedTensor.PairLawBridge
import Papers.LowTotalDegree.RevisedTensor.LinearTable
import Papers.LowTotalDegree.RevisedTensor.PartialModes
import Papers.LowTotalDegree.RevisedTensor.PowerPOVM
import Papers.LowTotalDegree.RevisedTensor.TableSDP
import Papers.LowTotalDegree.RevisedTensor.RectPartialPrediction
import Papers.LowTotalDegree.RevisedTensor.ProductLaw
import Papers.LowTotalDegree.RevisedTensor.PartialPrediction
import Papers.LowTotalDegree.RevisedTensor.ResidualDefect
import Papers.LowTotalDegree.RevisedTensor.WeightedSupport
import Papers.LowTotalDegree.RevisedTensor.SupportCompression
import Papers.LowTotalDegree.RevisedTensor.WeightedOneVector
import Papers.LowTotalDegree.RevisedTensor.OuterRemoval
import Papers.LowTotalDegree.RevisedTensor.OuterError
import Papers.LowTotalDegree.RevisedTensor.CentralReplacement
import Papers.LowTotalDegree.RevisedTensor.LeftHistory
import Papers.LowTotalDegree.RevisedTensor.OuterVector
import Papers.LowTotalDegree.RevisedTensor.OuterFraction
import Papers.LowTotalDegree.RevisedTensor.CheckedCoefficient
import Papers.LowTotalDegree.RevisedTensor.ChallengerMix
import Papers.LowTotalDegree.RevisedTensor.ChallengerCovariance
import Papers.LowTotalDegree.RevisedTensor.ChallengerProbe
import Papers.LowTotalDegree.RevisedTensor.ModulusKrausLift
import Papers.LowTotalDegree.RevisedTensor.AbsCommutator
import Papers.LowTotalDegree.RevisedTensor.OneSidedCheck
import Papers.LowTotalDegree.RevisedTensor.RepeatedCheckScalar
import Papers.LowTotalDegree.RevisedTensor.StateCheckProbe
import Papers.LowTotalDegree.RevisedTensor.StateCheckIteration
import Papers.LowTotalDegree.RevisedTensor.StateCheckCost
import Papers.LowTotalDegree.RevisedTensor.EnvelopeCost
import Papers.LowTotalDegree.RevisedTensor.StateCheck
import Papers.LowTotalDegree.RevisedTensor.BlockContraction
import Papers.LowTotalDegree.RevisedTensor.BlockDilationMass
import Papers.LowTotalDegree.RevisedTensor.DilationCollision
import Papers.LowTotalDegree.RevisedTensor.DilationPair
import Papers.LowTotalDegree.RevisedTensor.DilationGram
import Papers.LowTotalDegree.RevisedTensor.DilationError
import Papers.LowTotalDegree.RevisedTensor.BlockCommutator
import Papers.LowTotalDegree.RevisedTensor.ConcreteDefect
import Papers.LowTotalDegree.RevisedTensor.HermitianBasis
import Papers.LowTotalDegree.RevisedTensor.CovarianceFeasible
import Papers.LowTotalDegree.RevisedTensor.CovarianceChoice
import Papers.LowTotalDegree.RevisedTensor.Covariance
import Papers.LowTotalDegree.RevisedTensor.RealSpectrum
import Papers.LowTotalDegree.RevisedTensor.FourCopy
import Papers.LowTotalDegree.RevisedTensor.DiagonalChange
import Papers.LowTotalDegree.RevisedTensor.FourCopyTrace
import Papers.LowTotalDegree.RevisedTensor.DiagonalFractions
import Papers.LowTotalDegree.RevisedTensor.MarginalModes
import Papers.LowTotalDegree.RevisedTensor.PowerClosure
import Papers.LowTotalDegree.RevisedTensor.RegularizedDomain
import Papers.LowTotalDegree.RevisedTensor.RootChange
import Papers.LowTotalDegree.RevisedTensor.Variational

open Papers.LowTotalDegree.RevisedTensor

#print axioms four_fraction_scalar
#print axioms reflected_pair_score
#print axioms four_position_score_le
#print axioms marginal_modes_error
#print axioms selected_mass
#print axioms outer_bounds_incompatible
#print axioms select_regularized_pair
#print axioms extend_challenger
#print axioms regularizedDomain_compact
#print axioms regularizedDomain_convex
#print axioms regularized_matrix_pd
#print axioms supremum_convex_challenger
#print axioms supremum_concave_pair
#print axioms payoff_sup_eq_inverse
#print axioms inverseForm_mix_le
#print axioms continuous_inverseForm
#print axioms weightedScore_bounds
#print axioms weightedScore_mix_challenger
#print axioms weightedScore_eq_inverse
#print axioms root_diff_pos
#print axioms root_change_trace
#print axioms exp_neg_hundred_lt_cutoff
#print axioms error_le_of_power_threshold
#print axioms jointIndex_penalty_factor
#print axioms penalty_mix_le
#print axioms payoff_mix_maximizer
#print axioms weightedScore_attained
#print axioms weightedScore_mix_maximizer
#print axioms payoff_congr
#print axioms payoff_sup_congr_le
#print axioms payoff_sup_congr_eq
#print axioms inverseForm_diagonal
#print axioms diagonal_pair_payoff
#print axioms weightedScore_self_change
#print axioms reflected_hs_factor
#print axioms hs_append_le
#print axioms weighted_trace_sq_ge
#print axioms reflected_hs_lower
#print axioms weightedScore_self_diagonal
#print axioms quad_cross_le
#print axioms quad_cross_ge
#print axioms triple_split
#print axioms four_copy_bound
#print axioms four_copy_bound_of_marginal
#print axioms four_copy_contradiction
#print axioms normalized_diagonal_coeff
#print axioms normalized_test_pd
#print axioms real_posDef_of_complex
#print axioms real_spectral_coordinates
#print axioms spectral_payoff_change
#print axioms rotateList_hermitian
#print axioms pair_product_reflected_amplitudes
#print axioms rotate_pair_product
#print axioms weightedScore_self_real_pair
#print axioms sqrt_transpose_eq
#print axioms sqrt_is_real
#print axioms normalized_test_real
#print axioms weightedScore_covariance_self
#print axioms rotateList_marginal
#print axioms covarianceColumn_marginal
#print axioms hsSquare_eq_entry_sum
#print axioms mixed_covariance_pair_trace
#print axioms weightedScore_covariance_self_trace
#print axioms rotate_pair_mixed
#print axioms weightedScore_covariance_upper
#print axioms covariance_trace_bounds
#print axioms continuous_weightedScore_internal
#print axioms continuous_covarianceMarginal
#print axioms covarianceMarginal_mix
#print axioms covMass_mix
#print axioms covGram_mix_left
#print axioms covGram_mix_right
#print axioms continuous_covarianceObjective
#print axioms covarianceObjective_convex
#print axioms covarianceObjective_concave
#print axioms covariance_choice_regularized
#print axioms psd_entry_norm_le_trace
#print axioms realCovariance_trace_compact
#print axioms listCovariances_closed
#print axioms testCovariances_closed
#print axioms listCovariances_convex
#print axioms testCovariances_convex
#print axioms listCovariances_compact
#print axioms testCovariances_compact
#print axioms covarianceMarginal_psd
#print axioms covariance_choice_on_constraints
#print axioms coefficientProbe_trace_sum
#print axioms coefficientTest_compact
#print axioms coefficientProbe_one
#print axioms reference_covariances
#print axioms covariance_mass_of_singleton
#print axioms trace_mul_hermitian_im
#print axioms exists_complete_hermitian_basis
#print axioms hermitian_basis_entries
#print axioms hermitian_basis_sandwich
#print axioms hermitian_basis_identity_marginal
#print axioms hermitian_basis_singleton
#print axioms hermitian_basis_parseval
#print axioms hermitian_basis_entry_probes
#print axioms hermitian_basis_product_probe
#print axioms covarianceBilinear
#print axioms covarianceBilinear_factor
#print axioms covarianceBilinear_columns
#print axioms blockDefectForm
#print axioms blockDefect
#print axioms blockDefectForm_self
#print axioms blockCovarianceDefect
#print axioms blockCovarianceDefect_columns
#print axioms covarianceBilinear_singleton
#print axioms blockCovarianceDefect_singleton_feasible
#print axioms block_sqrt_split
#print axioms block_sqrt_diagonal
#print axioms blockDefect_off_diagonal
#print axioms blockDefect_check_mass
#print axioms blockDefect_nonneg
#print axioms blockDefect_le_mass
#print axioms cross_trace_mono
#print axioms hermitian_commutator_square
#print axioms block_commutator_budget
#print axioms block_nonprojective_budget
#print axioms sqrt_effect_dominates
#print axioms block_sqrt_commutator_budget
#print axioms effect_sqrt_cube_dominates_square
#print axioms rectSquare
#print axioms localDilationError
#print axioms dilation_cross_terms
#print axioms dilation_error_exact
#print axioms adjoint_sub_mul_le
#print axioms dilation_error_uniform
#print axioms weighted_sandwich_trace
#print axioms dilation_error_averaged
#print axioms dilation_cube_budget
#print axioms dilation_error_budget
#print axioms rectSquare_trace_output
#print axioms right_gram_collapse
#print axioms left_gram_collapse
#print axioms state_gram_collapse
#print axioms complete_right_error
#print axioms rectSquare_adjoint
#print axioms complete_left_error
#print axioms composed_gram_complete
#print axioms restrict_rectSquare_le
#print axioms rectangular_conjugation_difference
#print axioms localDilationError_pair
#print axioms rectSquare_weighted_triangle
#print axioms restricted_replacement
#print axioms capped_left_gram
#print axioms pair_error_first
#print axioms pair_error_commuted
#print axioms pair_error_commutator
#print axioms pair_error_budget
#print axioms groupedE
#print axioms groupedE_adjoint
#print axioms groupedE_sq
#print axioms groupedE_complete
#print axioms groupedE_fine
#print axioms groupedE_compress
#print axioms rectSquare_entries
#print axioms groupedE_sandwich
#print axioms groupedE_pair_sandwich
#print axioms rectSquare_isometry
#print axioms grouped_pair_entry_sum
#print axioms grouped_single_entry_sum
#print axioms ideal_entry_collision
#print axioms ideal_block_collision
#print axioms dilation_contraction_arithmetic
#print axioms ideal_naimark_list_collision
#print axioms rectSquare_masked_compare
#print axioms grouped_naimark_error_budget
#print axioms pairMask
#print axioms pairMask_sum
#print axioms singleMask
#print axioms singleMask_sum
#print axioms one_point_compare
#print axioms two_point_compare
#print axioms projected_lift_gram
#print axioms kraus_lift_gram
#print axioms rectSquare_neg
#print axioms pair_lift_cost
#print axioms checkedListDefect
#print axioms joint_sum_left
#print axioms defect_masked_single
#print axioms defect_masked_pair
#print axioms original_kraus_sandwich
#print axioms ideal_single_sandwich
#print axioms ideal_pair_sandwich
#print axioms original_single_mass
#print axioms original_pair_mass
#print axioms joint_sum_last
#print axioms joint_sum_middle
#print axioms ideal_lifted_mass
#print axioms ideal_pair_gram
#print axioms original_pair_gram
#print axioms CommonBlockLaw
#print axioms block_dilation_contraction
#print axioms checkChannel
#print axioms checkEnvelope
#print axioms checkChannel_psd
#print axioms checkEnvelope_posDef
#print axioms checkEnvelope_state
#print axioms checkEnvelope_channel
#print axioms sqrt_det_unit_of_posDef
#print axioms inverse_root_sandwich
#print axioms inverse_root_cap
#print axioms stateCheckFactor
#print axioms stateCheckFactor_gram_cap
#print axioms stateCheckFactor_effect_cap
#print axioms stateCheckFactor_contraction
#print axioms sandwich_list_cap
#print axioms stateCheck_left_marginal
#print axioms stateCheck_right_marginal
#print axioms stateCheck_error_split
#print axioms stateCheck_root_budget
#print axioms stateCheck_factor_change
#print axioms positive_part_witness
#print axioms weighted_trace_cauchy
#print axioms rectSquare_projection_le
#print axioms trace_covariance_change
#print axioms checkEnvelope_weighted_cost
#print axioms rectSquare_left_contraction
#print axioms rectSquare_right_contraction
#print axioms weighted_double_sandwich_change
#print axioms stateCheck_small_change
#print axioms arrayDefect
#print axioms arrayDefect_change
#print axioms arrayMass_change
#print axioms stateCheck_defect_recurrence
#print axioms stateCheck_M6
#print axioms stateCheck_commonBlock_M6
#print axioms ListProbeBound
#print axioms matrixCoefficient_sandwich
#print axioms quadraticForm_sandwich
#print axioms realForm_sub_right
#print axioms realForm_psd_nonneg
#print axioms realForm_cap
#print axioms realForm_sum
#print axioms stateCheck_probe_contraction
#print axioms realForm_real_smul
#print axioms homogeneous_no_prediction
#print axioms ninety_checks_budget
#print axioms weightedCheckedList
#print axioms check_smul_adjoint
#print axioms check_smul_left_gram
#print axioms check_smul_right_gram
#print axioms check_smul_mass
#print axioms check_smul_probe
#print axioms check_smul_defect
#print axioms weightedCheckedList_mass
#print axioms weightedCheckedList_defect
#print axioms weightedCheckedList_reflection
#print axioms average_state_cap
#print axioms weighted_stateCheck_left
#print axioms weighted_stateCheck_right
#print axioms weighted_stateCheck_probe
#print axioms CheckPath
#print axioms checkPathFintype
#print axioms checkedListPower
#print axioms checkPathReflect
#print axioms checkedListPower_reflection
#print axioms checkedListPower_marginals
#print axioms checkedListPower_probe
#print axioms checkedListPower_ninety
#print axioms rectSquare_sub_trace
#print axioms oneSidedCheck_point
#print axioms oneSidedCheck_cost
#print axioms stateCheck_oneSided
#print axioms rectSquare_unitary_conjugate
#print axioms abs_diagonal_commutator
#print axioms hermitian_abs_commutator
#print axioms hermitian_cfc_abs_sqrt
#print axioms rectSquare_fromBlocks
#print axioms sqrt_block_diag
#print axioms rectangular_modulus_commutator
#print axioms rectangular_modulus_lift
#print axioms rectSquare_isometric_lift
#print axioms krausRepeat
#print axioms krausRepeat_complete
#print axioms krausRepeatProj
#print axioms krausRepeatProj_adjoint
#print axioms krausRepeat_slice
#print axioms answer_mask_commutator_count
#print axioms krausRepeat_commutator_count
#print axioms krausRepeat_offdiag
#print axioms krausOff
#print axioms blockDefect_as_offAvg
#print axioms block_modulus_defect
#print axioms challengerPair
#print axioms challengerPair_reflect
#print axioms challengerPair_left_exact
#print axioms challengerPair_mass_exact
#print axioms challengerPair_marginals
#print axioms challengerPair_mass_lower
#print axioms challengerRoot
#print axioms challenger_regularizer_pd
#print axioms challengerRoot_psd
#print axioms challengerRoot_cap
#print axioms challengerRoot_split
#print axioms challengerRoot_state_cap
#print axioms challengerPair_bounds
#print axioms appendChallenger
#print axioms challengerRow
#print axioms singletonLift
#print axioms singletonLift_mul
#print axioms singletonLift_psd
#print axioms singletonLift_one
#print axioms challengerRow_gram
#print axioms challengerRow_block
#print axioms challengerRow_modulus
#print axioms appendChallenger_gram
#print axioms challengerPair_defect
#print axioms checkedChallenger_ninety
#print axioms realForm_matrix_smul
#print axioms challengerProbe_sum_cap
#print axioms challenger_mixed_probe
#print axioms probe_adjoint
#print axioms listProbe_adjoint
#print axioms listProbe_union
#print axioms checkAlong
#print axioms checkPathHistory
#print axioms checkPathInput
#print axioms checkedListPower_history
#print axioms checkAlong_mix
#print axioms checkPathAt
#print axioms checkPathAt_history
#print axioms checkPathAt_input
#print axioms checkPathAt_reassemble
#print axioms checkPathEquiv
#print axioms checkedListPower_mix
#print axioms challenger_mixed_root_probe
#print axioms challenger_checked_probe_constant
#print axioms listCoordinate
#print axioms listGram
#print axioms listCoordinate_reflect
#print axioms listGram_real
#print axioms listGram_mass
#print axioms listCoordinate_star
#print axioms listGram_marginal
#print axioms realForm_rect_gram
#print axioms operatorProbe
#print axioms listGram_probe
#print axioms covarianceBilinear_rect
#print axioms listGram_defect
#print axioms listGram_reindex
#print axioms listGram_union
#print axioms listCoordinate_covarianceColumn
#print axioms listGram_covarianceColumn
#print axioms stateProbe
#print axioms stateProbe_apply
#print axioms stateProbe_of_probe_bound
#print axioms operatorProbe_entry
#print axioms entry_probe_state
#print axioms stateProbe_trace_cap
#print axioms stateProbe_compact
#print axioms exists_state_floor
#print axioms stateProbe_identity_cap
#print axioms covarianceMarginal_trace
#print axioms hermitian_basis_card
#print axioms stateProbe_references
#print axioms probe_bound_of_stateProbe
#print axioms checkPathReflect_involutive
#print axioms pairPathSwap
#print axioms checkedPairGram_real
#print axioms checkedChallenger_feasible
#print axioms select_state_covariances
#print axioms state_mixed_trace_lower
#print axioms challenger_score_lower
#print axioms listCoordinate_real_mix
#print axioms mixed_covarianceColumn_gram
#print axioms mixedTestFamily
#print axioms mixedTestFamily_real
#print axioms checked_mixedTest_feasible
#print axioms historySlotOne
#print axioms historySlotTwo
#print axioms historySlotOne_real
#print axioms historySlotTwo_real
#print axioms rotate_historySlotOne
#print axioms rotate_historySlotTwo
#print axioms historySlotOne_gram
#print axioms historySlotTwo_gram
#print axioms checkAlong_adjoint
#print axioms listCoordinate_real_mix_indices
#print axioms checked_mixedTest_gram
#print axioms checked_pair_gram_history
#print axioms weightedScore_outer_change
#print axioms checked_outer_fraction
#print axioms threeIndexBasis
#print axioms outerCoeff
#print axioms outerCoeff_diagonal
#print axioms threeIndexBasis_right
#print axioms outerCoeff_spectral
#print axioms outerCoeff_pd
#print axioms outerFraction_spectral
#print axioms outerVector_entries
#print axioms rotate_outer_pair
#print axioms rotate_checked_history
#print axioms checked_outer_score_diagonal
#print axioms leftAlong
#print axioms leftAlong_mul
#print axioms leftAlong_sub
#print axioms left_step_isometry
#print axioms leftAlong_isometry
#print axioms leftAlong_weighted_isometry
#print axioms challengerRoot_difference_mass
#print axioms centralSandwich_contraction
#print axioms centralRoot_distance
#print axioms challengerRoot_central_replacement
#print axioms checkedListPower_prefix_defect
#print axioms leftCheckedPath
#print axioms leftCheckedPath_succ
#print axioms leftCheckedPath_at
#print axioms left_step_list_isometry
#print axioms checkAlong_telescope
#print axioms checkedListPower_oneSided
#print axioms rectSquare_list_triangle
#print axioms rectSquare_weighted_score_change
#print axioms state_append_cap
#print axioms state_pair_triple_mass
#print axioms append_list_mass
#print axioms append_list_distance
#print axioms checkedPair_distance_total
#print axioms outer_removal_constant
#print axioms rotateList_square_sum
#print axioms rotateList_gram_of_unitary
#print axioms weighted_history_score_transport
#print axioms checkAlong_mass_of_marginal

#print axioms Papers.LowTotalDegree.RevisedTensor.checked_outer_removal

#print axioms Papers.LowTotalDegree.RevisedTensor.weighted_one_vector_faithful
#print axioms Papers.LowTotalDegree.RevisedTensor.support_trace
#print axioms Papers.LowTotalDegree.RevisedTensor.support_compress_povm
#print axioms Papers.LowTotalDegree.RevisedTensor.support_square
#print axioms Papers.LowTotalDegree.RevisedTensor.support_defect
#print axioms Papers.LowTotalDegree.RevisedTensor.support_realForm
#print axioms Papers.LowTotalDegree.RevisedTensor.blockDefect_real_smul
#print axioms Papers.LowTotalDegree.RevisedTensor.positive_support_decomposition
#print axioms Papers.LowTotalDegree.RevisedTensor.weighted_one_vector
#print axioms Papers.LowTotalDegree.RevisedTensor.blockDefect_triangle
#print axioms Papers.LowTotalDegree.RevisedTensor.residual_defect_budget
#print axioms Papers.LowTotalDegree.RevisedTensor.residual_prediction
#print axioms Papers.LowTotalDegree.RevisedTensor.blockDefect_le_original_loss
#print axioms Papers.LowTotalDegree.RevisedTensor.rank_lt_of_annihilates
#print axioms Papers.LowTotalDegree.RevisedTensor.unit_outer_complement
#print axioms Papers.LowTotalDegree.RevisedTensor.unit_outer_complement_scaled
#print axioms Papers.LowTotalDegree.RevisedTensor.extract_rank_one
#print axioms Papers.LowTotalDegree.RevisedTensor.tableScore_add
#print axioms Papers.LowTotalDegree.RevisedTensor.tableScore_outer
#print axioms Papers.LowTotalDegree.RevisedTensor.extract_partial_ensemble
#print axioms Papers.LowTotalDegree.RevisedTensor.realize_partial_ensemble
#print axioms Papers.LowTotalDegree.RevisedTensor.partial_table_faithful
#print axioms Papers.LowTotalDegree.RevisedTensor.rectangular_support
#print axioms Papers.LowTotalDegree.RevisedTensor.rectangular_compress_moment
#print axioms Papers.LowTotalDegree.RevisedTensor.support_complement_psd
#print axioms Papers.LowTotalDegree.RevisedTensor.extendSupport_isPOVM
#print axioms Papers.LowTotalDegree.RevisedTensor.extendSupport_compress
#print axioms Papers.LowTotalDegree.RevisedTensor.partial_table_of_frames
#print axioms Papers.LowTotalDegree.RevisedTensor.partial_table_rectangular
#print axioms Papers.LowTotalDegree.RevisedTensor.CommonBlockLaw.prod
#print axioms Papers.LowTotalDegree.RevisedTensor.CommonBlockLaw.HasCollision.prod
#print axioms Papers.LowTotalDegree.RevisedTensor.sum_kronecker_prod
#print axioms Papers.LowTotalDegree.RevisedTensor.povm_kronecker
#print axioms Papers.LowTotalDegree.RevisedTensor.joint_trace_kronecker
#print axioms Papers.LowTotalDegree.RevisedTensor.tensor_point_success
#print axioms Papers.LowTotalDegree.RevisedTensor.product_grouped_effect
#print axioms Papers.LowTotalDegree.RevisedTensor.product_average
#print axioms Papers.LowTotalDegree.RevisedTensor.powerIndexEquiv
#print axioms Papers.LowTotalDegree.RevisedTensor.lawPower_collision
#print axioms Papers.LowTotalDegree.RevisedTensor.effectPower_povm
#print axioms Papers.LowTotalDegree.RevisedTensor.matrixPower_trace
#print axioms Papers.LowTotalDegree.RevisedTensor.power_average
#print axioms Papers.LowTotalDegree.RevisedTensor.power_point_success
#print axioms Papers.LowTotalDegree.RevisedTensor.tableOperator_psd
#print axioms Papers.LowTotalDegree.RevisedTensor.tableOperator_moment
#print axioms Papers.LowTotalDegree.RevisedTensor.table_optimal_certificate
#print axioms Papers.LowTotalDegree.RevisedTensor.tensor_majorizes
#print axioms Papers.LowTotalDegree.RevisedTensor.collective_score_le
#print axioms Papers.LowTotalDegree.RevisedTensor.effectPower_coordinate
#print axioms Papers.LowTotalDegree.RevisedTensor.weightedOutcome_nonneg
#print axioms Papers.LowTotalDegree.RevisedTensor.weightedOutcome_sum
#print axioms Papers.LowTotalDegree.RevisedTensor.weightedOutcome_coordinate
#print axioms Papers.LowTotalDegree.RevisedTensor.best_coordinate_tables
#print axioms Papers.LowTotalDegree.RevisedTensor.scaled_marginal_mode_error
#print axioms Papers.LowTotalDegree.RevisedTensor.separate_modes_for_state
#print axioms Papers.LowTotalDegree.RevisedTensor.labelOperatorPower_table
#print axioms Papers.LowTotalDegree.RevisedTensor.labelOperatorPower_majorant
#print axioms Papers.LowTotalDegree.RevisedTensor.matrixPower_square_trace
#print axioms Papers.LowTotalDegree.RevisedTensor.collective_power_score_le
#print axioms Papers.LowTotalDegree.RevisedTensor.collective_power_postprocess_le
#print axioms Papers.LowTotalDegree.RevisedTensor.indexEquiv_separate
#print axioms Papers.LowTotalDegree.RevisedTensor.partial_to_separate
#print axioms Papers.LowTotalDegree.RevisedTensor.rectPointLoss_power
#print axioms Papers.LowTotalDegree.RevisedTensor.matrixPower_normalized
#print axioms Papers.LowTotalDegree.RevisedTensor.povm_decidable_transport
#print axioms Papers.LowTotalDegree.RevisedTensor.filtered_sum_decidable_transport
#print axioms Papers.LowTotalDegree.RevisedTensor.actual_power_threshold
#print axioms Papers.LowTotalDegree.RevisedTensor.rectPointLoss_bounds
#print axioms Papers.LowTotalDegree.RevisedTensor.tableOperator_le_density
#print axioms Papers.LowTotalDegree.RevisedTensor.rect_linear_table_prediction
#print axioms Papers.LowTotalDegree.RevisedTensor.pointMarginal
#print axioms Papers.LowTotalDegree.RevisedTensor.pairJoint
#print axioms Papers.LowTotalDegree.RevisedTensor.pairJoint_symmetric
#print axioms Papers.LowTotalDegree.RevisedTensor.fromDistinctPairs
#print axioms Papers.LowTotalDegree.RevisedTensor.fromDistinctPairs_collision
#print axioms Papers.LowTotalDegree.RevisedTensor.evaluatedEffect_povm
#print axioms Papers.LowTotalDegree.RevisedTensor.averagedEffect_rule
#print axioms Papers.LowTotalDegree.RevisedTensor.averagedEffect_povm
#print axioms Papers.LowTotalDegree.RevisedTensor.average_trace_moment
