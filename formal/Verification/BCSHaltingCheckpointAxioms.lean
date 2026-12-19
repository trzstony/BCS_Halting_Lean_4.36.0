import Papers.LowTotalDegree.BCSHalting.TilingSemantics
import Papers.LowTotalDegree.BCSHalting.TilingRelators
import Papers.LowTotalDegree.BCSHalting.PeriodicWang
import Papers.LowTotalDegree.BCSHalting.ContinuousSharpLine
import Papers.LowTotalDegree.BCSHalting.SharpLine
import Papers.LowTotalDegree.BCSHalting.ContinuousEvents
import Papers.LowTotalDegree.BCSHalting.RankOneTableOptimum
import Papers.LowTotalDegree.BCSHalting.SharpLinearTable
import Papers.LowTotalDegree.BCSHalting.SharpEnsembleBound
import Papers.LowTotalDegree.BCSHalting.FreshJointTrace
import Papers.LowTotalDegree.BCSHalting.FreshOperatorStep
import Papers.LowTotalDegree.BCSHalting.FreshCostIdentities
import Papers.LowTotalDegree.BCSHalting.FreshNorm
import Papers.LowTotalDegree.BCSHalting.OperatorJointError
import Papers.LowTotalDegree.BCSHalting.FreshDilation
import Papers.LowTotalDegree.BCSHalting.NormalizedEnsemble
import Papers.LowTotalDegree.BCSHalting.JointMoments
import Papers.LowTotalDegree.BCSHalting.TorusRepresentation
import Papers.LowTotalDegree.BCSHalting.VectorDeviation
import Papers.LowTotalDegree.BCSHalting.OptimalLabels
import Papers.LowTotalDegree.BCSHalting.TilingRingAction
import Papers.LowTotalDegree.BCSHalting.WangTorus
import Papers.LowTotalDegree.BCSHalting.ConditionalVariance
import Papers.LowTotalDegree.BCSHalting.OptimalAbstention
import Papers.LowTotalDegree.BCSHalting.JointError
import Papers.LowTotalDegree.BCSHalting.EnsembleStationarity
import Papers.LowTotalDegree.BCSHalting.ProjectiveDecoderSelection
import Papers.LowTotalDegree.BCSHalting.AbstentionDefect
import Papers.LowTotalDegree.BCSHalting.SharpSupport
import Papers.LowTotalDegree.BCSHalting.AdjustedCheck
import Papers.LowTotalDegree.BCSHalting.CenteredScore
import Papers.LowTotalDegree.BCSHalting.CheckMassLoss
import Papers.LowTotalDegree.BCSHalting.CheckRecurrence
import Papers.LowTotalDegree.BCSHalting.CheckScalarStep
import Papers.LowTotalDegree.BCSHalting.DiagonalQuestionLabels
import Papers.LowTotalDegree.BCSHalting.EnsembleConstants
import Papers.LowTotalDegree.BCSHalting.FiniteGateTransfer
import Papers.LowTotalDegree.BCSHalting.IndependentCheck
import Papers.LowTotalDegree.BCSHalting.IntegerCertificates
import Papers.LowTotalDegree.BCSHalting.OffDiagonalCheck
import Papers.LowTotalDegree.BCSHalting.ProbeContraction
import Papers.LowTotalDegree.BCSHalting.SharpChallenger
import Papers.LowTotalDegree.BCSHalting.SharpCheckIteration
import Papers.LowTotalDegree.BCSHalting.SharpCheckStep
import Papers.LowTotalDegree.BCSHalting.SharpCheckTelescope
import Papers.LowTotalDegree.BCSHalting.ThreeVariableRows
import Papers.LowTotalDegree.BCSHalting.UnitaryFourierMeasurement

open Papers.LowTotalDegree.BCSHalting

#print axioms adjusted_trace_loss
#print axioms stateCheck_small_change_4096
#print axioms centered_score_change
#print axioms centered_history_score_transport
#print axioms independent_mass_loss
#print axioms finite_check_budget
#print axioms one_sixty_check_budget
#print axioms defect_m6
#print axioms mass_m6
#print axioms check_removal_margin
#print axioms discarded_direction_coordinate
#print axioms retained_direction_coordinate
#print axioms full_direction_labels_agree
#print axioms truncated_labels_agree_of_retained
#print axioms raw_and_truncated_labels_differ
#print axioms ensemble_scalar_close
#print axioms RingExpr.eval_transfer
#print axioms RingExpr.transfer_four_and_corner
#print axioms independent_sandwich_change
#print axioms coefficient_check_160
#print axioms defect_check_160
#print axioms check_mass_slack
#print axioms outer_removal_slack
#print axioms four_copy_slack
#print axioms ensemble_closing_constant
#print axioms prior_table_constant_too_large
#print axioms semidecision_gap_numerators
#print axioms jointMass_split
#print axioms offDiagMass_comparison
#print axioms stateCheck_probe_contraction_at
#print axioms homogeneous_no_prediction_at
#print axioms weighted_stateCheck_probe_at
#print axioms checkedListPower_probe_at
#print axioms checkedChallenger_one_sixty
#print axioms sharpChallenger_feasible
#print axioms sharp_mixedTest_feasible
#print axioms checkedListPower_one_sixty
#print axioms sharp_check_step
#print axioms stateCheck_oneSided_4096
#print axioms variable_cost_telescope
#print axioms telescope_reindex
#print axioms sharp_checkedListPower_oneSided
#print axioms encode_decodeThreeAnswer
#print axioms decode_encodeThreeAnswer
#print axioms responseAtSlot_decode_encode
#print axioms mixed_fourier_parseval
#print axioms fourierCoeff_star
#print axioms sum_adjoint_fourier_mul_self
#print axioms sharp_centered_outer_removal
#print axioms sharp_centered_four_copy
#print axioms appended_covariance_mass
#print axioms sharp_challenger_centered_lower
#print axioms checkedPair_rotation_gram
#print axioms sharp_one_vector_faithful
#print axioms sharp_one_vector
#print axioms sharp_defect_lower
#print axioms ensemble_compact
#print axioms ensembleCost_continuous
#print axioms ensemble_minimizer
#print axioms optimal_ensemble_move
#print axioms optimal_ensemble_range_minimum
#print axioms optimal_abstention_no_prediction
#print axioms abstention_defect_mass
#print axioms optimal_abstention_defect_mass
#print axioms Selection.borelMeasurable_compact_argmin_selector
#print axioms measurable_three_bounds
#print axioms projective_set_compact
#print axioms projective_set_nonempty
#print axioms measurable_projective_decoders
#print axioms normalized_quadratic_stationarity
#print axioms optimal_ensemble_replace_pair
#print axioms column_rotation_expansion
#print axioms column_rotation_expansion_sub
#print axioms optimal_columns_cross_trace
#print axioms trace_column_outer
#print axioms optimal_columns_orthogonal_cost
#print axioms optimal_column_support_annihilates
#print axioms optimal_column_support_projection
#print axioms exists_abstention_support
#print axioms columnNormSq_multiply
#print axioms realForm_le_of_psd_sub
#print axioms columnNormSq_real_smul
#print axioms projected_column_overlap
#print axioms overlap_sum_identity
#print axioms abstention_overlap_bound
#print axioms columnOuter_sum
#print axioms columnOuter_cap
#print axioms effect_square_le
#print axioms abstaining_table_is_effect
#print axioms optimal_abstention_overlap
#print axioms hermitian_abs_cross_trace
#print axioms hermitian_abs_hs_le
#print axioms hermitianDilation_hermitian
#print axioms block_trace
#print axioms block_diagonal_psd
#print axioms abs_hermitianDilation
#print axioms hermitianDilation_hs
#print axioms block_difference
#print axioms block_diagonal_hs
#print axioms rectangular_abs_hs_le
#print axioms matrixStack_gram
#print axioms matrixStack_sub
#print axioms psd_square_annihilates
#print axioms hsSquare_sqrt_triangle
#print axioms abstention_root_close
#print axioms abstention_filter_close
#print axioms ensemble_pgm_sandwich
#print axioms realize_ensemble
#print axioms ensemble_cost_controls_defect
#print axioms optimal_abstention_mass
#print axioms conditional_legal_word_error
#print axioms error_sum_covers_disagreement
#print axioms conditional_block_error
#print axioms conditional_double_error
#print axioms nonmax_label_le_half
#print axioms differs_mass_lower
#print axioms weighted_error_deviation
#print axioms weighted_replace_both_errors
#print axioms joint_error_aggregate
#print axioms trace_point_sharpness
#print axioms conditional_operator_variance
#print axioms finite_partition_labels
#print axioms finite_partition_labels_avoid
#print axioms periodic_label_of_finite_steps
#print axioms periodic_label_of_corner
#print axioms periodic_label_of_normalized_corner
#print axioms preserves_closure_of_preserves_generators
#print axioms mem_cornerNormalizer_of_generators
#print axioms periodic_label_of_generators
#print axioms mem_cornerNormalizer_single_moving
#print axioms commute_closure_of_commute_generators
#print axioms inverse_translation_of_corner_inverse
#print axioms periodic_label_of_corner_generators
#print axioms periodic_label_of_finite_ring_image
#print axioms Wang.decodeTileSet_encodeTileSet
#print axioms Wang.decodeTileSet_surjective
#print axioms Wang.encodeTileSet_computable
#print axioms Wang.decodeTileSet_computable
#print axioms Wang.torusTileableBool_eq_true
#print axioms Wang.single_cell_torus
#print axioms realForm_square_le
#print axioms vectorSquare_nonneg
#print axioms trace_outer_sq
#print axioms weighted_vector_deviation
#print axioms conditional_vector_variance
#print axioms exists_realForm_max_deviation
#print axioms vectorSquare_pos
#print axioms vectorSquare_real_scale
#print axioms normalized_column
#print axioms abstainingCost_table_realForm
#print axioms optimal_table_point_maximum
#print axioms optimal_table_mean_error
#print axioms independent_error_product_bound
#print axioms TorusRepresentation.translate_conj_v
#print axioms TorusRepresentation.translate_conj_tile
#print axioms TorusRepresentation.forbidden_product_zero
#print axioms TorusRepresentation.corner_projection_nonzero
#print axioms TorusRepresentation.corner_projection_idempotent
#print axioms TorusRepresentation.corner_shift_inverse
#print axioms TorusRepresentation.translate_conj_e
#print axioms TorusRepresentation.translate_conj_shift
#print axioms TorusRepresentation.link_mul_v
#print axioms TorusRepresentation.translate_conj_link
#print axioms TorusRepresentation.tile_partition
#print axioms TorusRepresentation.tile_product
#print axioms TorusRepresentation.end_finite
#print axioms TorusRepresentation.translate_units_commute
#print axioms TorusRepresentation.shifts_commute
#print axioms TorusRepresentation.tile_commutes_e
#print axioms TorusRepresentation.tile_commutes_v
#print axioms TorusRepresentation.tile_commutes_shift
#print axioms TorusRepresentation.tile_commutes_link
#print axioms TorusRepresentation.translationUnit_commute
#print axioms TorusRepresentation.shift_on_complement
#print axioms TorusRepresentation.v_between_corners
#print axioms TorusRepresentation.link_between_corners
#print axioms TorusRepresentation.torus_steps_commute
#print axioms TorusRepresentation.torus_forbidden_products
#print axioms realForm_one_eq_vectorSquare
#print axioms normalized_table_columns
#print axioms optimal_normalized_table_columns
#print axioms joint_avg_first
#print axioms joint_avg_second
#print axioms joint_avg_independent
#print axioms joint_avg_weighted_point
#print axioms common_block_error_product
#print axioms common_block_joint_error_lower
#print axioms common_block_joint_error
#print axioms realForm_finset
#print axioms unit_povm_distribution
#print axioms grouped_word_effect
#print axioms grouped_word_error
#print axioms operator_joint_error
#print axioms optimal_operator_joint_error
#print axioms fresh_rectSquare_sub
#print axioms fresh_dilation_exact
#print axioms fresh_dilation_budget
#print axioms sqrt_mul_support_inverse
#print axioms fresh_gram_feasible
#print axioms fresh_return_ensemble
#print axioms fresh_supported_columns
#print axioms fresh_point_update
#print axioms rectangular_state_gram_bound
#print axioms fresh_one_leg_state_replacement
#print axioms fresh_one_leg_replacement
#print axioms fresh_grouped_projection_replacement
#print axioms fresh_two_leg_norm
#print axioms fresh_lost_norm
#print axioms rectSquare_isometry_left
#print axioms projection_rectSquare
#print axioms fine_mask_mass
#print axioms grouped_accept_error_mass
#print axioms fresh_independent_cost
#print axioms accept_error_complement
#print axioms fresh_marginal_projected_cost
#print axioms fresh_operator_step
#print axioms freshJointTrace
#print axioms fresh_joint_trace_eq
#print axioms optimal_fresh_operator_step
#print axioms fresh_trace_skew
#print axioms sum_right_rectSquare
#print axioms fresh_weight_cross_bound
#print axioms fresh_weight_delta
#print axioms fresh_weight_change
#print axioms optimal_fresh_weight_change
#print axioms fresh_cost_square
#print axioms fresh_lost_square
#print axioms sharp_abstaining_ensemble_bound
#print axioms sharp_simultaneous_prediction
#print axioms sharp_defect_point_ensembles
#print axioms pointEnsembleOptimum
#print axioms sharp_defect_le_point_optimum
#print axioms tableEnsembleOptimum
#print axioms sharp_ensemble_optima
#print axioms rankOneTableCost
#print axioms rank_one_table_best
#print axioms table_optimum_le_rank_one
#print axioms rank_one_table_attainment
#print axioms sharp_rank_one_prediction
#print axioms sharp_table_of_frames
#print axioms sharp_rect_linear_table_prediction
#print axioms sharp_tagged_table_prediction
#print axioms sharp_decoded_predictor
#print axioms sharpBlockConstant
#print axioms sharp_density_table
#print axioms sharp_density_predictor
#print axioms sharp_block
#print axioms sharp_line_with_R
#print axioms sharp_line_classical
#print axioms sharp_line_absolute
#print axioms sharp_line_classical_seeded
#print axioms sharp_line_absolute_seeded
#print axioms continuous_seed_kron
#print axioms continuous_rawBorn
#print axioms measurable_rawBorn
#print axioms rawBorn_bounds
#print axioms continuous_rawBlockLoss
#print axioms continuous_rawDecodeLeft
#print axioms continuous_rawDecodeAgree
#print axioms continuous_rawDecodeWhole
#print axioms sharp_density_table_legal
#print axioms supportedProjectors
#print axioms supportedProjectors_compact
#print axioms supportedProjectors_nonempty
#print axioms sharp_block_measurable
#print axioms sharp_block_integrated
#print axioms sharp_line_absolute_integrated
#print axioms Wang.axis_periodic_to_torus
#print axioms Wang.torus_to_axis_periodic
#print axioms Wang.axis_periodic_iff_finite_torus
#print axioms Wang.axis_periods_of_independent
#print axioms Wang.doubly_periodic_iff_finite_torus

#print axioms Papers.LowTotalDegree.BCSHalting.TilingWitness.axis_tiling
#print axioms Papers.LowTotalDegree.BCSHalting.TilingWitness.ofTorus
#print axioms Papers.LowTotalDegree.BCSHalting.TilingWitness.doubly_periodic_iff_finite_algebra
#print axioms Papers.LowTotalDegree.BCSHalting.tilingRelators
#print axioms Papers.LowTotalDegree.BCSHalting.RelatorExpr.lift_polynomial

#print axioms Papers.LowTotalDegree.BCSHalting.tilingRelators_vanish_iff
#print axioms Papers.LowTotalDegree.BCSHalting.doubly_periodic_iff_finite_relator_model
