import Rerandomization
#print axioms Rerandomization.optimal_of_largest_feasible

open Rerandomization

#print axioms mul_varianceRatio
#print axioms momentLoss_eq_sum_div
#print axioms varianceRatio_of_boundary

#print axioms moment_boundary_of_parts
#print axioms MomentBoundary.lower_limit
#print axioms MomentBoundary.truncated
#print axioms MomentBoundary.average
#print axioms MomentBoundary.split_cap
#print axioms MomentBoundary.split_average
#print axioms MomentBoundary.identity

#print axioms MomentSymmetry.mean_zero
#print axioms MomentSymmetry.cross_zero
#print axioms MomentSymmetry.diag_eq
#print axioms MomentSymmetry.diag_varianceRatio
#print axioms MomentSymmetry.covariance_eq
#print axioms weightedRatio_le_max
#print axioms weightedRatio_attained

#print axioms varianceRatio_of_integrals
#print axioms MomentSymmetry.diag_of_boundary

#print axioms Rerandomization.Duality.gap_nonneg
#print axioms Rerandomization.Duality.Quantile.mean_sub
#print axioms Rerandomization.Duality.ae_eq_of_gap_zero
#print axioms Rerandomization.Duality.score_integrable
#print axioms Rerandomization.Duality.mean_score
#print axioms Rerandomization.Duality.decomposition
#print axioms Rerandomization.Duality.attain
#print axioms Rerandomization.Duality.gap_le
#print axioms Rerandomization.Duality.lower_bound
#print axioms Rerandomization.Duality.ae_eq_of_attain
#print axioms Rerandomization.Duality.complementary_of_attain
#print axioms Rerandomization.Duality.ae_eq_of_le_complementary
#print axioms Rerandomization.Duality.CovarianceCap.diag
#print axioms Rerandomization.Duality.CovarianceCap.block
#print axioms Rerandomization.Duality.block_trace
#print axioms Rerandomization.Duality.lower_bound_of_covariance

#print axioms Ellipsoid.floor_max
#print axioms Ellipsoid.swap_diff
#print axioms Ellipsoid.sign_eq
#print axioms Ellipsoid.swap_pi
#print axioms Ellipsoid.swap_integral
#print axioms Ellipsoid.equal_weight
#print axioms Ellipsoid.block_diag
#print axioms Ellipsoid.pair_sign
#print axioms Ellipsoid.strict_region
#print axioms Ellipsoid.moment_strict
#print axioms Ellipsoid.block_order
#print axioms Ellipsoid.sign_preserving
#print axioms Ellipsoid.floor_variance

#print axioms Rerandomization.Calibration.continuous_max
#print axioms Rerandomization.Calibration.exists_floor
#print axioms Rerandomization.Calibration.exists_interior
#print axioms Rerandomization.Calibration.singleton_range
#print axioms Rerandomization.Calibration.continuous_truncated
#print axioms Rerandomization.Calibration.continuous_cdf
#print axioms Rerandomization.Calibration.continuous_quantile
#print axioms Rerandomization.Calibration.continuous_ratio
#print axioms Rerandomization.Calibration.quantile_exists
#print axioms Rerandomization.Calibration.level_null
#print axioms Rerandomization.Calibration.strict_cdf
#print axioms Rerandomization.Calibration.continuous_score
#print axioms Rerandomization.Calibration.continuous_calibration
#print axioms Rerandomization.Calibration.floor_solution

#print axioms Rerandomization.Contour.chain
#print axioms Rerandomization.Contour.thresholds
#print axioms Rerandomization.Contour.state_deriv
#print axioms Rerandomization.Contour.loss_eq
#print axioms Rerandomization.Contour.loss_deriv
#print axioms Rerandomization.Contour.interior_signs
#print axioms Rerandomization.Contour.loss_deriv_x
#print axioms Rerandomization.Contour.directions
#print axioms Rerandomization.Contour.exists_optimal
#print axioms Rerandomization.Contour.optimal_on_contour

#print axioms Rerandomization.Calibration.multiplier_nonneg
#print axioms Rerandomization.Calibration.weight_eq
#print axioms Rerandomization.Calibration.Candidate.feasible
#print axioms Rerandomization.Calibration.Candidate.complementary
#print axioms Rerandomization.Calibration.Candidate.optimal_unique
#print axioms Rerandomization.Calibration.Candidate.same_max
#print axioms Rerandomization.Calibration.block_axis
#print axioms Rerandomization.Calibration.Geometry.score_eq
#print axioms Rerandomization.Calibration.Geometry.continuous_score
#print axioms Rerandomization.Calibration.Geometry.axis_score
#print axioms Rerandomization.Calibration.Geometry.ball_of_radius_lt
#print axioms Rerandomization.Calibration.Geometry.radius_le
#print axioms Rerandomization.Calibration.Geometry.identify
#print axioms Rerandomization.Calibration.injOn_floor
#print axioms Rerandomization.Calibration.continuous_family
#print axioms Rerandomization.Calibration.strictAnti_floor
#print axioms Rerandomization.MomentBoundary.ballMoment

#print axioms Rerandomization.FloorModel.dim_pos
#print axioms Rerandomization.FloorModel.ball_score
#print axioms Rerandomization.FloorModel.ball_quantile
#print axioms Rerandomization.FloorModel.ball_null
#print axioms Rerandomization.FloorModel.mean_X
#print axioms Rerandomization.FloorModel.ball_trace
#print axioms Rerandomization.FloorModel.trace_le
#print axioms Rerandomization.FloorModel.trace_minimum
#print axioms Rerandomization.FloorModel.symmetric
#print axioms Rerandomization.FloorModel.hy
#print axioms Rerandomization.FloorModel.feasible_iff
#print axioms Rerandomization.FloorModel.optimal_of_slack
#print axioms Rerandomization.FloorModel.active
#print axioms Rerandomization.FloorModel.euclidean_level
#print axioms Rerandomization.FloorModel.euclidean
#print axioms Rerandomization.FloorModel.ball_value
#print axioms Rerandomization.FloorModel.radial
#print axioms Rerandomization.FloorModel.main_theorem

#print axioms Rerandomization.Gaussian.atomless
#print axioms Rerandomization.Gaussian.full_support
#print axioms Rerandomization.Gaussian.interval_pos
#print axioms Rerandomization.Gaussian.neg_preserving
#print axioms Rerandomization.Gaussian.square_integrable
#print axioms Rerandomization.Gaussian.product_support
#print axioms Rerandomization.Gaussian.open_pos
#print axioms Rerandomization.Gaussian.signs
#print axioms Rerandomization.Gaussian.coord_sq
#print axioms Rerandomization.Gaussian.continuous_Q
#print axioms Rerandomization.Gaussian.integrable_Q
#print axioms Rerandomization.Gaussian.integrable_sq_cut
#print axioms Rerandomization.Gaussian.even
#print axioms Rerandomization.Gaussian.continuous_block
#print axioms Rerandomization.Gaussian.integrable_block
#print axioms Rerandomization.Gaussian.form_eq
#print axioms Rerandomization.Gaussian.integrable_form
#print axioms Rerandomization.Gaussian.integrable_cut
#print axioms Rerandomization.Gaussian.square_atomless
#print axioms Rerandomization.Gaussian.level_null
#print axioms Rerandomization.Gaussian.coord_order
#print axioms Rerandomization.Gaussian.form_null
#print axioms Rerandomization.Gaussian.quantile
#print axioms Rerandomization.Gaussian.truncated_eq
#print axioms Rerandomization.Gaussian.ratio_order
#print axioms Rerandomization.Gaussian.geometry
#print axioms Rerandomization.Gaussian.candidate
#print axioms Rerandomization.Gaussian.centered
#print axioms Rerandomization.Gaussian.coordMean
#print axioms Rerandomization.Gaussian.covariance
#print axioms Rerandomization.Gaussian.covariance_trace
#print axioms Rerandomization.Gaussian.directions
#print axioms Rerandomization.Gaussian.V
#print axioms Rerandomization.Gaussian.bounded
#print axioms Rerandomization.Gaussian.cap
#print axioms Rerandomization.Gaussian.ellipsoid_covariance
#print axioms Rerandomization.Gaussian.variance
#print axioms Rerandomization.Gaussian.model
#print axioms Rerandomization.Gaussian.model_X
#print axioms Rerandomization.Gaussian.model_dim
#print axioms Rerandomization.Gaussian.sum_block
#print axioms Rerandomization.Gaussian.card_coord
#print axioms Rerandomization.Gaussian.radial_integral
#print axioms Rerandomization.Gaussian.radial_map
#print axioms Rerandomization.Gaussian.radial_mass
#print axioms Rerandomization.Gaussian.radial_moment
#print axioms Rerandomization.Gaussian.radial_shift
#print axioms Rerandomization.Gaussian.radialLaw
#print axioms Rerandomization.Gaussian.coord_integrable
#print axioms Rerandomization.Gaussian.coord_product_integrable

#check Rerandomization.Gaussian.main_theorem
#check Rerandomization.Gaussian.optimal_floor
#print axioms Rerandomization.Gaussian.model_radialLaw
#print axioms Rerandomization.Gaussian.main_theorem
#print axioms Rerandomization.Gaussian.optimal_floor
#print axioms Rerandomization.Gaussian.one_block
#print axioms Rerandomization.Gaussian.interior_midpoint

#check Rerandomization.Gaussian.interval_neg
#print axioms Rerandomization.Gaussian.interval_neg
#check Rerandomization.Gaussian.interval_zero
#print axioms Rerandomization.Gaussian.interval_zero
#check Rerandomization.Gaussian.interval_empty
#print axioms Rerandomization.Gaussian.interval_empty
#check Rerandomization.Gaussian.interval_real
#print axioms Rerandomization.Gaussian.interval_real
#check Rerandomization.Gaussian.interval_abs
#print axioms Rerandomization.Gaussian.interval_abs
#check Rerandomization.Gaussian.interval_gap
#print axioms Rerandomization.Gaussian.interval_gap
#check Rerandomization.Gaussian.interval_lt
#print axioms Rerandomization.Gaussian.interval_lt
#check Rerandomization.Gaussian.interval_le
#print axioms Rerandomization.Gaussian.interval_le
#check Rerandomization.Gaussian.interval_eq_iff
#print axioms Rerandomization.Gaussian.interval_eq_iff

#check Rerandomization.Gaussian.integrable_shift_sq
#print axioms Rerandomization.Gaussian.integrable_shift_sq
#check Rerandomization.Gaussian.integrable_shift_block
#print axioms Rerandomization.Gaussian.integrable_shift_block
#check Rerandomization.Gaussian.integrable_shift_form
#print axioms Rerandomization.Gaussian.integrable_shift_form
#check Rerandomization.Gaussian.centered_sq_mean
#print axioms Rerandomization.Gaussian.centered_sq_mean
#check Rerandomization.Gaussian.blockTrace
#print axioms Rerandomization.Gaussian.blockTrace
#check Rerandomization.Gaussian.blockTrace_eq
#print axioms Rerandomization.Gaussian.blockTrace_eq
#check Rerandomization.Gaussian.centered_block_mean
#print axioms Rerandomization.Gaussian.centered_block_mean
#check Rerandomization.Gaussian.mean_shift_form
#print axioms Rerandomization.Gaussian.mean_shift_form
#check Rerandomization.Gaussian.centered_form_mean
#print axioms Rerandomization.Gaussian.centered_form_mean
#check Rerandomization.Gaussian.weighted_blockTrace
#print axioms Rerandomization.Gaussian.weighted_blockTrace
#check Rerandomization.Gaussian.blockTrace_le
#print axioms Rerandomization.Gaussian.blockTrace_le
#check Rerandomization.Gaussian.sum_blockTrace_le
#print axioms Rerandomization.Gaussian.sum_blockTrace_le
#check Rerandomization.Gaussian.trace_slack_nonneg
#print axioms Rerandomization.Gaussian.trace_slack_nonneg
#check Rerandomization.Gaussian.mean_penalty_nonneg
#print axioms Rerandomization.Gaussian.mean_penalty_nonneg
#check Rerandomization.Gaussian.mean_penalty_eq_zero
#print axioms Rerandomization.Gaussian.mean_penalty_eq_zero

#check Rerandomization.ShiftedQuantile.cdf_integrable
#check Rerandomization.ShiftedQuantile.layer_cake
#check Rerandomization.ShiftedQuantile.decomposition
#check Rerandomization.ShiftedQuantile.cdf_gap_le
#check Rerandomization.ShiftedQuantile.mean_le
#check Rerandomization.ShiftedQuantile.mean_lt
#check Rerandomization.ShiftedQuantile.mean_eq_iff
#print axioms Rerandomization.ShiftedQuantile.cdf_integrable
#print axioms Rerandomization.ShiftedQuantile.layer_cake
#print axioms Rerandomization.ShiftedQuantile.decomposition
#print axioms Rerandomization.ShiftedQuantile.cdf_gap_le
#print axioms Rerandomization.ShiftedQuantile.mean_le
#print axioms Rerandomization.ShiftedQuantile.mean_lt
#print axioms Rerandomization.ShiftedQuantile.mean_eq_iff

#check Rerandomization.Gaussian.SpectralMap.ofPosDef
#check Rerandomization.Gaussian.SpectralMap.scale
#check Rerandomization.Gaussian.SpectralMap.coords
#check Rerandomization.Gaussian.SpectralMap.T
#check Rerandomization.Gaussian.SpectralMap.direction
#check Rerandomization.Gaussian.SpectralMap.T_apply
#check Rerandomization.Gaussian.SpectralMap.T_symm_apply
#check Rerandomization.Gaussian.SpectralMap.direction_apply
#check Rerandomization.Gaussian.SpectralMap.direction_sq
#check Rerandomization.Gaussian.SpectralMap.repr_T
#check Rerandomization.Gaussian.SpectralMap.norm_T_sq
#check Rerandomization.Gaussian.SpectralMap.inv_eigen
#check Rerandomization.Gaussian.SpectralMap.mahalanobis_T
#print axioms Rerandomization.Gaussian.SpectralMap.ofPosDef
#print axioms Rerandomization.Gaussian.SpectralMap.scale
#print axioms Rerandomization.Gaussian.SpectralMap.coords
#print axioms Rerandomization.Gaussian.SpectralMap.T
#print axioms Rerandomization.Gaussian.SpectralMap.direction
#print axioms Rerandomization.Gaussian.SpectralMap.T_apply
#print axioms Rerandomization.Gaussian.SpectralMap.T_symm_apply
#print axioms Rerandomization.Gaussian.SpectralMap.direction_apply
#print axioms Rerandomization.Gaussian.SpectralMap.direction_sq
#print axioms Rerandomization.Gaussian.SpectralMap.repr_T
#print axioms Rerandomization.Gaussian.SpectralMap.norm_T_sq
#print axioms Rerandomization.Gaussian.SpectralMap.inv_eigen
#print axioms Rerandomization.Gaussian.SpectralMap.mahalanobis_T

#check Rerandomization.Gaussian.shiftMass
#print axioms Rerandomization.Gaussian.shiftMass
#check Rerandomization.Gaussian.shift_step
#print axioms Rerandomization.Gaussian.shift_step
#check Rerandomization.Gaussian.shift_le
#print axioms Rerandomization.Gaussian.shift_le
#check Rerandomization.Gaussian.shift_lt
#print axioms Rerandomization.Gaussian.shift_lt
#check Rerandomization.Gaussian.form_shift_le
#print axioms Rerandomization.Gaussian.form_shift_le
#check Rerandomization.Gaussian.form_shift_lt
#print axioms Rerandomization.Gaussian.form_shift_lt

#check Rerandomization.Gaussian.inner_map_eq_sum
#print axioms Rerandomization.Gaussian.inner_map_eq_sum
#check Rerandomization.Gaussian.map_law
#print axioms Rerandomization.Gaussian.map_law
#check Rerandomization.Gaussian.map_original
#print axioms Rerandomization.Gaussian.map_original
#check Rerandomization.Gaussian.preserving_law
#print axioms Rerandomization.Gaussian.preserving_law
#check Rerandomization.Gaussian.preserving_original
#print axioms Rerandomization.Gaussian.preserving_original
#check Rerandomization.Gaussian.mass_preimage
#print axioms Rerandomization.Gaussian.mass_preimage
#check Rerandomization.Gaussian.mass_original
#print axioms Rerandomization.Gaussian.mass_original
#check Rerandomization.Gaussian.ae_preimage_iff
#print axioms Rerandomization.Gaussian.ae_preimage_iff
#check Rerandomization.Gaussian.ae_original_iff
#print axioms Rerandomization.Gaussian.ae_original_iff
#check Rerandomization.Gaussian.realize_event
#print axioms Rerandomization.Gaussian.realize_event
#check Rerandomization.Gaussian.integrable_preimage_iff
#print axioms Rerandomization.Gaussian.integrable_preimage_iff
#check Rerandomization.Gaussian.setIntegral_preimage
#print axioms Rerandomization.Gaussian.setIntegral_preimage
#check Rerandomization.Gaussian.setIntegral_original
#print axioms Rerandomization.Gaussian.setIntegral_original
#check Rerandomization.Gaussian.mean_preimage
#print axioms Rerandomization.Gaussian.mean_preimage
#check Rerandomization.Gaussian.mean_original
#print axioms Rerandomization.Gaussian.mean_original

#check Rerandomization.Gaussian.form_quantile
#print axioms Rerandomization.Gaussian.form_quantile
#check Rerandomization.Gaussian.shift_mean_le
#print axioms Rerandomization.Gaussian.shift_mean_le
#check Rerandomization.Gaussian.shift_mean_lt
#print axioms Rerandomization.Gaussian.shift_mean_lt
#check Rerandomization.Gaussian.shift_mean_eq_iff
#print axioms Rerandomization.Gaussian.shift_mean_eq_iff
#check Rerandomization.Gaussian.quantile_le_trace
#print axioms Rerandomization.Gaussian.quantile_le_trace
#check Rerandomization.Gaussian.trace_eq_quantile_iff
#print axioms Rerandomization.Gaussian.trace_eq_quantile_iff
#check Rerandomization.Gaussian.ball_variance
#print axioms Rerandomization.Gaussian.ball_variance
#check Rerandomization.Gaussian.all_trace_bounds
#print axioms Rerandomization.Gaussian.all_trace_bounds
#check Rerandomization.Gaussian.V_congr
#print axioms Rerandomization.Gaussian.V_congr
#check Rerandomization.Gaussian.mp_le_V
#print axioms Rerandomization.Gaussian.mp_le_V
#check Rerandomization.Gaussian.all_feasible_iff
#print axioms Rerandomization.Gaussian.all_feasible_iff
#check Rerandomization.Gaussian.feasible_at_mp_iff
#print axioms Rerandomization.Gaussian.feasible_at_mp_iff

#check Rerandomization.Gaussian.covarianceMatrix
#print axioms Rerandomization.Gaussian.covarianceMatrix
#check Rerandomization.Gaussian.covariance_symm
#print axioms Rerandomization.Gaussian.covariance_symm
#check Rerandomization.Gaussian.covariance_isHermitian
#print axioms Rerandomization.Gaussian.covariance_isHermitian
#check Rerandomization.Gaussian.maxEigenvalue_isGreatest
#print axioms Rerandomization.Gaussian.maxEigenvalue_isGreatest
#check Rerandomization.Gaussian.V_eq_maxEigenvalue
#print axioms Rerandomization.Gaussian.V_eq_maxEigenvalue

#check Rerandomization.Gaussian.Original.mu
#print axioms Rerandomization.Gaussian.Original.mu
#check Rerandomization.Gaussian.Original.K
#print axioms Rerandomization.Gaussian.Original.K
#check Rerandomization.Gaussian.Original.loss
#print axioms Rerandomization.Gaussian.Original.loss
#check Rerandomization.Gaussian.Original.ratio
#print axioms Rerandomization.Gaussian.Original.ratio
#check Rerandomization.Gaussian.Original.ratios
#print axioms Rerandomization.Gaussian.Original.ratios
#check Rerandomization.Gaussian.Original.worst
#print axioms Rerandomization.Gaussian.Original.worst
#check Rerandomization.Gaussian.Original.trace_eq
#print axioms Rerandomization.Gaussian.Original.trace_eq
#check Rerandomization.Gaussian.SpectralMap.event
#print axioms Rerandomization.Gaussian.SpectralMap.event
#check Rerandomization.Gaussian.SpectralMap.projected_T
#print axioms Rerandomization.Gaussian.SpectralMap.projected_T
#check Rerandomization.Gaussian.SpectralMap.mu_eq
#print axioms Rerandomization.Gaussian.SpectralMap.mu_eq
#check Rerandomization.Gaussian.SpectralMap.loss_eq
#print axioms Rerandomization.Gaussian.SpectralMap.loss_eq
#check Rerandomization.Gaussian.SpectralMap.penalty_eq
#print axioms Rerandomization.Gaussian.SpectralMap.penalty_eq
#check Rerandomization.Gaussian.SpectralMap.trace_eq
#print axioms Rerandomization.Gaussian.SpectralMap.trace_eq
#check Rerandomization.Gaussian.SpectralMap.loss_le_iff
#print axioms Rerandomization.Gaussian.SpectralMap.loss_le_iff
#check Rerandomization.Gaussian.SpectralMap.trace_le_iff
#print axioms Rerandomization.Gaussian.SpectralMap.trace_le_iff
#check Rerandomization.Gaussian.integrable_shift_product
#print axioms Rerandomization.Gaussian.integrable_shift_product
#check Rerandomization.Gaussian.centered_product
#print axioms Rerandomization.Gaussian.centered_product
#check Rerandomization.Gaussian.projected_variance
#print axioms Rerandomization.Gaussian.projected_variance
#check Rerandomization.Gaussian.denominator_pos
#print axioms Rerandomization.Gaussian.denominator_pos
#check Rerandomization.Gaussian.SpectralMap.direction_norm
#print axioms Rerandomization.Gaussian.SpectralMap.direction_norm
#check Rerandomization.Gaussian.SpectralMap.coord_nonempty
#print axioms Rerandomization.Gaussian.SpectralMap.coord_nonempty
#check Rerandomization.Gaussian.SpectralMap.ratio_eq
#print axioms Rerandomization.Gaussian.SpectralMap.ratio_eq
#check Rerandomization.Gaussian.SpectralMap.ratios_eq
#print axioms Rerandomization.Gaussian.SpectralMap.ratios_eq
#check Rerandomization.Gaussian.SpectralMap.worst_eq
#print axioms Rerandomization.Gaussian.SpectralMap.worst_eq
#check Rerandomization.Gaussian.SpectralMap.constraint_iff
#print axioms Rerandomization.Gaussian.SpectralMap.constraint_iff
#check Rerandomization.Gaussian.SpectralMap.worst_eq_maxEigenvalue
#print axioms Rerandomization.Gaussian.SpectralMap.worst_eq_maxEigenvalue
#check Rerandomization.Gaussian.SpectralMap.all_ratios_le_iff
#print axioms Rerandomization.Gaussian.SpectralMap.all_ratios_le_iff

#check Rerandomization.Gaussian.form_quantile_unique
#check Rerandomization.Gaussian.all_decomposition
#check Rerandomization.Gaussian.all_lower_bound
#check Rerandomization.Gaussian.all_eq_of_attain
#check Rerandomization.Gaussian.floor_quantile
#check Rerandomization.Gaussian.floor_attains
#check Rerandomization.Gaussian.floor_mean_zero
#check Rerandomization.Gaussian.calibrated_floor
#check Rerandomization.Gaussian.all_floor_compare
#check Rerandomization.Gaussian.dual_quantile
#check Rerandomization.Gaussian.floor_saturation
#check Rerandomization.Gaussian.dualValues
#check Rerandomization.Gaussian.floor_dual_max
#check Rerandomization.Gaussian.all_duality
#print axioms Rerandomization.Gaussian.form_quantile_unique
#print axioms Rerandomization.Gaussian.all_decomposition
#print axioms Rerandomization.Gaussian.all_lower_bound
#print axioms Rerandomization.Gaussian.all_eq_of_attain
#print axioms Rerandomization.Gaussian.floor_quantile
#print axioms Rerandomization.Gaussian.floor_attains
#print axioms Rerandomization.Gaussian.floor_mean_zero
#print axioms Rerandomization.Gaussian.calibrated_floor
#print axioms Rerandomization.Gaussian.all_floor_compare
#print axioms Rerandomization.Gaussian.dual_quantile
#print axioms Rerandomization.Gaussian.floor_saturation
#print axioms Rerandomization.Gaussian.dualValues
#print axioms Rerandomization.Gaussian.floor_dual_max
#print axioms Rerandomization.Gaussian.all_duality

#check Rerandomization.Gaussian.AllFeasible
#print axioms Rerandomization.Gaussian.AllFeasible
#check Rerandomization.Gaussian.FloorChoice
#print axioms Rerandomization.Gaussian.FloorChoice
#check Rerandomization.Gaussian.continuous_M
#print axioms Rerandomization.Gaussian.continuous_M
#check Rerandomization.Gaussian.mp_lt_iff
#print axioms Rerandomization.Gaussian.mp_lt_iff
#check Rerandomization.Gaussian.choose_floor
#print axioms Rerandomization.Gaussian.choose_floor
#check Rerandomization.Gaussian.AllRegimes
#print axioms Rerandomization.Gaussian.AllRegimes
#check Rerandomization.Gaussian.all_regimes
#print axioms Rerandomization.Gaussian.all_regimes
#check Rerandomization.Gaussian.equal_weights
#print axioms Rerandomization.Gaussian.equal_weights
#check Rerandomization.Gaussian.distinct_weights
#print axioms Rerandomization.Gaussian.distinct_weights
#check Rerandomization.Gaussian.AllOptimum
#print axioms Rerandomization.Gaussian.AllOptimum
#check Rerandomization.Gaussian.loss_original_weights
#print axioms Rerandomization.Gaussian.loss_original_weights
#check Rerandomization.Gaussian.loss_congr
#print axioms Rerandomization.Gaussian.loss_congr
#check Rerandomization.Gaussian.AllOptimum.trace_value
#print axioms Rerandomization.Gaussian.AllOptimum.trace_value
#check Rerandomization.Gaussian.all_optimum
#print axioms Rerandomization.Gaussian.all_optimum
#check Rerandomization.Gaussian.all_main_theorem
#print axioms Rerandomization.Gaussian.all_main_theorem
#check Rerandomization.Gaussian.all_trace_corollary
#print axioms Rerandomization.Gaussian.all_trace_corollary

#check Rerandomization.Gaussian.Original.Feasible
#print axioms Rerandomization.Gaussian.Original.Feasible
#check Rerandomization.Gaussian.SpectralMap.blocks
#print axioms Rerandomization.Gaussian.SpectralMap.blocks
#check Rerandomization.Gaussian.SpectralMap.family
#print axioms Rerandomization.Gaussian.SpectralMap.family
#check Rerandomization.Gaussian.SpectralMap.region
#print axioms Rerandomization.Gaussian.SpectralMap.region
#check Rerandomization.Gaussian.SpectralMap.event_region
#print axioms Rerandomization.Gaussian.SpectralMap.event_region
#check Rerandomization.Gaussian.SpectralMap.region_level
#print axioms Rerandomization.Gaussian.SpectralMap.region_level
#check Rerandomization.Gaussian.SpectralMap.euclidean_region
#print axioms Rerandomization.Gaussian.SpectralMap.euclidean_region
#check Rerandomization.Gaussian.SpectralMap.mahalanobis_region
#print axioms Rerandomization.Gaussian.SpectralMap.mahalanobis_region
#check Rerandomization.Gaussian.SpectralMap.region_properties
#print axioms Rerandomization.Gaussian.SpectralMap.region_properties
#check Rerandomization.Gaussian.SpectralMap.event_ae_region
#print axioms Rerandomization.Gaussian.SpectralMap.event_ae_region
#check Rerandomization.Gaussian.SpectralMap.event_feasible
#print axioms Rerandomization.Gaussian.SpectralMap.event_feasible
#check Rerandomization.Gaussian.SpectralMap.Regimes
#print axioms Rerandomization.Gaussian.SpectralMap.Regimes
#check Rerandomization.Gaussian.SpectralMap.regimes
#print axioms Rerandomization.Gaussian.SpectralMap.regimes
#check Rerandomization.Gaussian.SpectralMap.Minimum
#print axioms Rerandomization.Gaussian.SpectralMap.Minimum
#check Rerandomization.Gaussian.SpectralMap.CenteredMinimum
#print axioms Rerandomization.Gaussian.SpectralMap.CenteredMinimum
#check Rerandomization.Gaussian.SpectralMap.centered_minimum
#print axioms Rerandomization.Gaussian.SpectralMap.centered_minimum
#check Rerandomization.Gaussian.original_main_theorem
#print axioms Rerandomization.Gaussian.original_main_theorem
#check Rerandomization.Gaussian.original_trace_corollary
#print axioms Rerandomization.Gaussian.original_trace_corollary

#check Rerandomization.Gaussian.Joint.X
#print axioms Rerandomization.Gaussian.Joint.X
#check Rerandomization.Gaussian.Joint.A
#print axioms Rerandomization.Gaussian.Joint.A
#check Rerandomization.Gaussian.Joint.F
#print axioms Rerandomization.Gaussian.Joint.F
#check Rerandomization.Gaussian.Joint.G
#print axioms Rerandomization.Gaussian.Joint.G
#check Rerandomization.Gaussian.Joint.continuous_X
#print axioms Rerandomization.Gaussian.Joint.continuous_X
#check Rerandomization.Gaussian.Joint.continuous_Y
#print axioms Rerandomization.Gaussian.Joint.continuous_Y
#check Rerandomization.Gaussian.Joint.measurable_A
#print axioms Rerandomization.Gaussian.Joint.measurable_A
#check Rerandomization.Gaussian.Joint.integrable_G
#print axioms Rerandomization.Gaussian.Joint.integrable_G
#check Rerandomization.Gaussian.Joint.F_pos
#print axioms Rerandomization.Gaussian.Joint.F_pos
#check Rerandomization.Gaussian.Joint.Xminus
#print axioms Rerandomization.Gaussian.Joint.Xminus
#check Rerandomization.Gaussian.Joint.Yminus
#print axioms Rerandomization.Gaussian.Joint.Yminus
#check Rerandomization.Gaussian.Joint.a
#print axioms Rerandomization.Gaussian.Joint.a
#check Rerandomization.Gaussian.Joint.b
#print axioms Rerandomization.Gaussian.Joint.b
#check Rerandomization.Gaussian.Joint.continuous_Xminus
#print axioms Rerandomization.Gaussian.Joint.continuous_Xminus
#check Rerandomization.Gaussian.Joint.continuous_Yminus
#print axioms Rerandomization.Gaussian.Joint.continuous_Yminus
#check Rerandomization.Gaussian.Joint.continuous_a
#print axioms Rerandomization.Gaussian.Joint.continuous_a
#check Rerandomization.Gaussian.Joint.continuous_b
#print axioms Rerandomization.Gaussian.Joint.continuous_b
#check Rerandomization.Gaussian.Joint.refresh
#print axioms Rerandomization.Gaussian.Joint.refresh
#check Rerandomization.Gaussian.Joint.refresh_preserving
#print axioms Rerandomization.Gaussian.Joint.refresh_preserving
#check Rerandomization.Gaussian.Joint.refresh_block
#print axioms Rerandomization.Gaussian.Joint.refresh_block
#check Rerandomization.Gaussian.Joint.one_block_preserving
#print axioms Rerandomization.Gaussian.Joint.one_block_preserving
#check Rerandomization.Gaussian.Joint.block_cut
#print axioms Rerandomization.Gaussian.Joint.block_cut
#check Rerandomization.Gaussian.Joint.block_map
#print axioms Rerandomization.Gaussian.Joint.block_map
#check Rerandomization.Gaussian.Joint.refresh_mem
#print axioms Rerandomization.Gaussian.Joint.refresh_mem
#check Rerandomization.Gaussian.Joint.refresh_integral
#print axioms Rerandomization.Gaussian.Joint.refresh_integral
#check Rerandomization.Gaussian.Joint.F_eq
#print axioms Rerandomization.Gaussian.Joint.F_eq
#check Rerandomization.Gaussian.Joint.G_eq
#print axioms Rerandomization.Gaussian.Joint.G_eq

#check Rerandomization.Gaussian.Joint.signed_level_null
#print axioms Rerandomization.Gaussian.Joint.signed_level_null
#check Rerandomization.Gaussian.Joint.erase_level_null
#print axioms Rerandomization.Gaussian.Joint.erase_level_null
#check Rerandomization.Gaussian.Joint.switch_iff
#print axioms Rerandomization.Gaussian.Joint.switch_iff
#check Rerandomization.Gaussian.Joint.switch_null
#print axioms Rerandomization.Gaussian.Joint.switch_null
#check Rerandomization.Gaussian.Joint.a_null
#print axioms Rerandomization.Gaussian.Joint.a_null
#check Rerandomization.Gaussian.Joint.b_null
#print axioms Rerandomization.Gaussian.Joint.b_null
#check Rerandomization.Gaussian.Joint.regular_ae
#print axioms Rerandomization.Gaussian.Joint.regular_ae
#check Rerandomization.Gaussian.Joint.one_switch_iff
#print axioms Rerandomization.Gaussian.Joint.one_switch_iff
#check Rerandomization.Gaussian.Joint.one_regular_ae
#print axioms Rerandomization.Gaussian.Joint.one_regular_ae

#check Rerandomization.MomentBoundary.continuousOn_q
#check Rerandomization.MomentBoundary.qBound
#check Rerandomization.MomentBoundary.qBound_nonneg
#check Rerandomization.MomentBoundary.norm_q_le
#check Rerandomization.MomentBoundary.J_sub_le
#check Rerandomization.MomentBoundary.cap_sub_le
#check Rerandomization.MomentBoundary.J_cap_lip_left
#check Rerandomization.MomentBoundary.J_cap_lip_right
#check Rerandomization.MomentBoundary.integrable_C_cap
#check Rerandomization.MomentBoundary.integrable_J_cap
#check Rerandomization.MomentBoundary.integrable_q_cap
#check Rerandomization.MomentBoundary.integrable_active
#print axioms Rerandomization.MomentBoundary.continuousOn_q
#print axioms Rerandomization.MomentBoundary.qBound
#print axioms Rerandomization.MomentBoundary.qBound_nonneg
#print axioms Rerandomization.MomentBoundary.norm_q_le
#print axioms Rerandomization.MomentBoundary.J_sub_le
#print axioms Rerandomization.MomentBoundary.cap_sub_le
#print axioms Rerandomization.MomentBoundary.J_cap_lip_left
#print axioms Rerandomization.MomentBoundary.J_cap_lip_right
#print axioms Rerandomization.MomentBoundary.integrable_C_cap
#print axioms Rerandomization.MomentBoundary.integrable_J_cap
#print axioms Rerandomization.MomentBoundary.integrable_q_cap
#print axioms Rerandomization.MomentBoundary.integrable_active

#check Rerandomization.MomentBoundary.hasDerivAt_J
#print axioms Rerandomization.MomentBoundary.hasDerivAt_J
#check Rerandomization.MomentBoundary.hasDerivAt_J_cap
#print axioms Rerandomization.MomentBoundary.hasDerivAt_J_cap
#check Rerandomization.Gaussian.Joint.T
#print axioms Rerandomization.Gaussian.Joint.T
#check Rerandomization.Gaussian.Joint.S
#print axioms Rerandomization.Gaussian.Joint.S
#check Rerandomization.Gaussian.Joint.section_dx
#print axioms Rerandomization.Gaussian.Joint.section_dx
#check Rerandomization.Gaussian.Joint.section_dy
#print axioms Rerandomization.Gaussian.Joint.section_dy
#check Rerandomization.Gaussian.Joint.Partials
#print axioms Rerandomization.Gaussian.Joint.Partials
#check Rerandomization.Gaussian.Joint.Partials.T_eq
#print axioms Rerandomization.Gaussian.Joint.Partials.T_eq
#check Rerandomization.Gaussian.Joint.Partials.S_eq
#print axioms Rerandomization.Gaussian.Joint.Partials.S_eq
#check Rerandomization.Gaussian.Joint.partials_of_regular
#print axioms Rerandomization.Gaussian.Joint.partials_of_regular
#check Rerandomization.Gaussian.Joint.partials
#print axioms Rerandomization.Gaussian.Joint.partials
#check Rerandomization.Gaussian.Joint.one_partials
#print axioms Rerandomization.Gaussian.Joint.one_partials

#check Rerandomization.Gaussian.Joint.F_x
#check Rerandomization.Gaussian.Joint.F_y
#check Rerandomization.Gaussian.Joint.RegularOn
#check Rerandomization.Gaussian.Joint.RegularOn.moments
#check Rerandomization.Gaussian.Joint.RegularOn.fx
#check Rerandomization.Gaussian.Joint.RegularOn.fy
#check Rerandomization.Gaussian.Joint.RegularOn.ct
#check Rerandomization.Gaussian.Joint.RegularOn.cs
#check Rerandomization.Gaussian.Joint.RegularOn.cx
#check Rerandomization.Gaussian.Joint.RegularOn.cy
#check Rerandomization.Gaussian.Joint.quadrant_partials
#check Rerandomization.Gaussian.Joint.one_partials_on
#check Rerandomization.Gaussian.Joint.one_sides
#print axioms Rerandomization.Gaussian.Joint.F_x
#print axioms Rerandomization.Gaussian.Joint.F_y
#print axioms Rerandomization.Gaussian.Joint.RegularOn
#print axioms Rerandomization.Gaussian.Joint.RegularOn.moments
#print axioms Rerandomization.Gaussian.Joint.RegularOn.fx
#print axioms Rerandomization.Gaussian.Joint.RegularOn.fy
#print axioms Rerandomization.Gaussian.Joint.RegularOn.ct
#print axioms Rerandomization.Gaussian.Joint.RegularOn.cs
#print axioms Rerandomization.Gaussian.Joint.RegularOn.cx
#print axioms Rerandomization.Gaussian.Joint.RegularOn.cy
#print axioms Rerandomization.Gaussian.Joint.quadrant_partials
#print axioms Rerandomization.Gaussian.Joint.one_partials_on
#print axioms Rerandomization.Gaussian.Joint.one_sides

#check Rerandomization.Gaussian.Joint.v
#print axioms Rerandomization.Gaussian.Joint.v
#check Rerandomization.Gaussian.Joint.Boundary
#print axioms Rerandomization.Gaussian.Joint.Boundary
#check Rerandomization.Gaussian.Joint.boundary
#print axioms Rerandomization.Gaussian.Joint.boundary
#check Rerandomization.Gaussian.Joint.one_boundary
#print axioms Rerandomization.Gaussian.Joint.one_boundary
#check Rerandomization.Gaussian.Joint.symmetric
#print axioms Rerandomization.Gaussian.Joint.symmetric
#check Rerandomization.Gaussian.Joint.zero_mean
#print axioms Rerandomization.Gaussian.Joint.zero_mean
#check Rerandomization.Gaussian.Joint.raw
#print axioms Rerandomization.Gaussian.Joint.raw
#check Rerandomization.Gaussian.Joint.symmetry
#print axioms Rerandomization.Gaussian.Joint.symmetry
#check Rerandomization.Gaussian.Joint.raw_trace
#print axioms Rerandomization.Gaussian.Joint.raw_trace
#check Rerandomization.Gaussian.Joint.cov_eq
#print axioms Rerandomization.Gaussian.Joint.cov_eq
#check Rerandomization.Gaussian.Joint.loss_eq
#print axioms Rerandomization.Gaussian.Joint.loss_eq
#check Rerandomization.Gaussian.Joint.variance_eq
#print axioms Rerandomization.Gaussian.Joint.variance_eq
#check Rerandomization.Gaussian.Joint.isotropic
#print axioms Rerandomization.Gaussian.Joint.isotropic
#check Rerandomization.Gaussian.Joint.Recovery
#print axioms Rerandomization.Gaussian.Joint.Recovery
#check Rerandomization.Gaussian.Joint.recovery
#print axioms Rerandomization.Gaussian.Joint.recovery
#check Rerandomization.Gaussian.Joint.joint_variance
#print axioms Rerandomization.Gaussian.Joint.joint_variance
#check Rerandomization.Gaussian.Joint.one_variance
#print axioms Rerandomization.Gaussian.Joint.one_variance

#check Rerandomization.Gaussian.Joint.differential_of_partials
#check Rerandomization.Gaussian.Joint.F_partialData
#check Rerandomization.Gaussian.Joint.F_contDiffAt
#check Rerandomization.Gaussian.Joint.G_partialData
#check Rerandomization.Gaussian.Joint.G_contDiffAt
#check Rerandomization.Gaussian.Joint.sum_weighted_S
#print axioms Rerandomization.Gaussian.Joint.differential_of_partials
#print axioms Rerandomization.Gaussian.Joint.F_partialData
#print axioms Rerandomization.Gaussian.Joint.F_contDiffAt
#print axioms Rerandomization.Gaussian.Joint.G_partialData
#print axioms Rerandomization.Gaussian.Joint.G_contDiffAt
#print axioms Rerandomization.Gaussian.Joint.sum_weighted_S

#check Rerandomization.Gaussian.formThreshold
#print axioms Rerandomization.Gaussian.formThreshold
#check Rerandomization.Gaussian.formEvent
#print axioms Rerandomization.Gaussian.formEvent
#check Rerandomization.Gaussian.formThreshold_pos
#print axioms Rerandomization.Gaussian.formThreshold_pos
#check Rerandomization.Gaussian.formEvent_quantile
#print axioms Rerandomization.Gaussian.formEvent_quantile
#check Rerandomization.Gaussian.formEvent_scale
#print axioms Rerandomization.Gaussian.formEvent_scale
#check Rerandomization.Gaussian.formEvent_open_gap
#print axioms Rerandomization.Gaussian.formEvent_open_gap
#check Rerandomization.Gaussian.formEvent_radius_le
#print axioms Rerandomization.Gaussian.formEvent_radius_le
#check Rerandomization.Gaussian.formEvent_normalized
#print axioms Rerandomization.Gaussian.formEvent_normalized
#check Rerandomization.Gaussian.formEvent_ae_iff
#print axioms Rerandomization.Gaussian.formEvent_ae_iff
#check Rerandomization.Gaussian.formEvent_floor
#print axioms Rerandomization.Gaussian.formEvent_floor
#check Rerandomization.Gaussian.formEvent_floor_iff
#print axioms Rerandomization.Gaussian.formEvent_floor_iff
#check Rerandomization.Gaussian.form_quantile_ae_iff
#print axioms Rerandomization.Gaussian.form_quantile_ae_iff
#check Rerandomization.Gaussian.formEvent_lower
#print axioms Rerandomization.Gaussian.formEvent_lower
#check Rerandomization.Gaussian.formEvent_upper
#print axioms Rerandomization.Gaussian.formEvent_upper
#check Rerandomization.Gaussian.formEvent_one
#print axioms Rerandomization.Gaussian.formEvent_one

#check Rerandomization.Gaussian.Joint.T_nonneg
#print axioms Rerandomization.Gaussian.Joint.T_nonneg
#check Rerandomization.Gaussian.Joint.S_nonneg
#print axioms Rerandomization.Gaussian.Joint.S_nonneg
#check Rerandomization.Gaussian.Joint.T_pos
#print axioms Rerandomization.Gaussian.Joint.T_pos
#check Rerandomization.Gaussian.Joint.S_pos
#print axioms Rerandomization.Gaussian.Joint.S_pos
#check Rerandomization.Gaussian.Joint.fx_nonneg
#print axioms Rerandomization.Gaussian.Joint.fx_nonneg
#check Rerandomization.Gaussian.Joint.fy_nonneg
#print axioms Rerandomization.Gaussian.Joint.fy_nonneg
#check Rerandomization.Gaussian.Joint.fx_pos
#print axioms Rerandomization.Gaussian.Joint.fx_pos
#check Rerandomization.Gaussian.Joint.fy_pos
#print axioms Rerandomization.Gaussian.Joint.fy_pos
#check Rerandomization.Gaussian.Joint.radial_pos
#print axioms Rerandomization.Gaussian.Joint.radial_pos
#check Rerandomization.Gaussian.Joint.deficit_pos
#print axioms Rerandomization.Gaussian.Joint.deficit_pos

#check Rerandomization.Gaussian.Joint.rayScore
#print axioms Rerandomization.Gaussian.Joint.rayScore
#check Rerandomization.Gaussian.Joint.continuous_rayScore
#print axioms Rerandomization.Gaussian.Joint.continuous_rayScore
#check Rerandomization.Gaussian.Joint.ray_event
#print axioms Rerandomization.Gaussian.Joint.ray_event
#check Rerandomization.Gaussian.Joint.ray_null
#print axioms Rerandomization.Gaussian.Joint.ray_null
#check Rerandomization.Gaussian.Joint.ray_strict
#print axioms Rerandomization.Gaussian.Joint.ray_strict
#check Rerandomization.Gaussian.Joint.ray_quantile
#print axioms Rerandomization.Gaussian.Joint.ray_quantile
#check Rerandomization.Gaussian.Joint.xAt
#print axioms Rerandomization.Gaussian.Joint.xAt
#check Rerandomization.Gaussian.Joint.yAt
#print axioms Rerandomization.Gaussian.Joint.yAt
#check Rerandomization.Gaussian.Joint.xAt_pos
#print axioms Rerandomization.Gaussian.Joint.xAt_pos
#check Rerandomization.Gaussian.Joint.yAt_pos
#print axioms Rerandomization.Gaussian.Joint.yAt_pos
#check Rerandomization.Gaussian.Joint.F_xAt
#print axioms Rerandomization.Gaussian.Joint.F_xAt
#check Rerandomization.Gaussian.Joint.xAt_unique
#print axioms Rerandomization.Gaussian.Joint.xAt_unique
#check Rerandomization.Gaussian.Joint.continuous_xAt_exp
#print axioms Rerandomization.Gaussian.Joint.continuous_xAt_exp
#check Rerandomization.Gaussian.Joint.continuousOn_xAt
#print axioms Rerandomization.Gaussian.Joint.continuousOn_xAt
#check Rerandomization.Gaussian.Joint.continuousOn_yAt
#print axioms Rerandomization.Gaussian.Joint.continuousOn_yAt
#check Rerandomization.Gaussian.Joint.form_bounds
#print axioms Rerandomization.Gaussian.Joint.form_bounds
#check Rerandomization.Gaussian.Joint.left_event
#print axioms Rerandomization.Gaussian.Joint.left_event
#check Rerandomization.Gaussian.Joint.right_event
#print axioms Rerandomization.Gaussian.Joint.right_event
#check Rerandomization.Gaussian.Joint.thresholds_left
#print axioms Rerandomization.Gaussian.Joint.thresholds_left
#check Rerandomization.Gaussian.Joint.thresholds_right
#print axioms Rerandomization.Gaussian.Joint.thresholds_right
#check Rerandomization.Gaussian.Joint.A_left
#print axioms Rerandomization.Gaussian.Joint.A_left
#check Rerandomization.Gaussian.Joint.A_right
#print axioms Rerandomization.Gaussian.Joint.A_right
#check Rerandomization.Gaussian.Joint.endpoint_quantiles
#print axioms Rerandomization.Gaussian.Joint.endpoint_quantiles
#check Rerandomization.Gaussian.Joint.ratio
#print axioms Rerandomization.Gaussian.Joint.ratio
#check Rerandomization.Gaussian.Joint.thresholds_of_mass
#print axioms Rerandomization.Gaussian.Joint.thresholds_of_mass
#check Rerandomization.Gaussian.Joint.clipRatio
#print axioms Rerandomization.Gaussian.Joint.clipRatio
#check Rerandomization.Gaussian.Joint.clipRatio_mem
#print axioms Rerandomization.Gaussian.Joint.clipRatio_mem
#check Rerandomization.Gaussian.Joint.A_clip
#print axioms Rerandomization.Gaussian.Joint.A_clip
#check Rerandomization.Gaussian.Joint.representative
#print axioms Rerandomization.Gaussian.Joint.representative
#check Rerandomization.Gaussian.Joint.singleton_interval
#print axioms Rerandomization.Gaussian.Joint.singleton_interval

#check Rerandomization.FiniteCounterexample.s
#print axioms Rerandomization.FiniteCounterexample.s
#check Rerandomization.FiniteCounterexample.s_pos
#print axioms Rerandomization.FiniteCounterexample.s_pos
#check Rerandomization.FiniteCounterexample.s_sq
#print axioms Rerandomization.FiniteCounterexample.s_sq
#check Rerandomization.FiniteCounterexample.score
#print axioms Rerandomization.FiniteCounterexample.score
#check Rerandomization.FiniteCounterexample.W
#print axioms Rerandomization.FiniteCounterexample.W
#check Rerandomization.FiniteCounterexample.total
#print axioms Rerandomization.FiniteCounterexample.total
#check Rerandomization.FiniteCounterexample.sample_variance
#print axioms Rerandomization.FiniteCounterexample.sample_variance
#check Rerandomization.FiniteCounterexample.assignments
#print axioms Rerandomization.FiniteCounterexample.assignments
#check Rerandomization.FiniteCounterexample.six
#print axioms Rerandomization.FiniteCounterexample.six
#check Rerandomization.FiniteCounterexample.diff
#print axioms Rerandomization.FiniteCounterexample.diff
#check Rerandomization.FiniteCounterexample.D
#print axioms Rerandomization.FiniteCounterexample.D
#check Rerandomization.FiniteCounterexample.code
#print axioms Rerandomization.FiniteCounterexample.code
#check Rerandomization.FiniteCounterexample.D_eq
#print axioms Rerandomization.FiniteCounterexample.D_eq
#check Rerandomization.FiniteCounterexample.scaled
#print axioms Rerandomization.FiniteCounterexample.scaled
#check Rerandomization.FiniteCounterexample.support
#print axioms Rerandomization.FiniteCounterexample.support
#check Rerandomization.FiniteCounterexample.values
#print axioms Rerandomization.FiniteCounterexample.values
#check Rerandomization.FiniteCounterexample.unique_code
#print axioms Rerandomization.FiniteCounterexample.unique_code
#check Rerandomization.FiniteCounterexample.selected
#print axioms Rerandomization.FiniteCounterexample.selected
#check Rerandomization.FiniteCounterexample.selected_image
#print axioms Rerandomization.FiniteCounterexample.selected_image
#check Rerandomization.FiniteCounterexample.recover
#print axioms Rerandomization.FiniteCounterexample.recover
#check Rerandomization.FiniteCounterexample.selected_inj
#print axioms Rerandomization.FiniteCounterexample.selected_inj
#check Rerandomization.FiniteCounterexample.selected_card
#print axioms Rerandomization.FiniteCounterexample.selected_card
#check Rerandomization.FiniteCounterexample.mass
#print axioms Rerandomization.FiniteCounterexample.mass
#check Rerandomization.FiniteCounterexample.uniform
#print axioms Rerandomization.FiniteCounterexample.uniform
#check Rerandomization.FiniteCounterexample.pairs
#print axioms Rerandomization.FiniteCounterexample.pairs
#check Rerandomization.FiniteCounterexample.fifteen
#print axioms Rerandomization.FiniteCounterexample.fifteen
#check Rerandomization.FiniteCounterexample.third
#print axioms Rerandomization.FiniteCounterexample.third
#check Rerandomization.FiniteCounterexample.split_pair
#print axioms Rerandomization.FiniteCounterexample.split_pair
#check Rerandomization.FiniteCounterexample.avg
#print axioms Rerandomization.FiniteCounterexample.avg
#check Rerandomization.FiniteCounterexample.V
#print axioms Rerandomization.FiniteCounterexample.V
#check Rerandomization.FiniteCounterexample.L
#print axioms Rerandomization.FiniteCounterexample.L
#check Rerandomization.FiniteCounterexample.avg_pair
#print axioms Rerandomization.FiniteCounterexample.avg_pair
#check Rerandomization.FiniteCounterexample.mean_pair
#print axioms Rerandomization.FiniteCounterexample.mean_pair
#check Rerandomization.FiniteCounterexample.variance_pair
#print axioms Rerandomization.FiniteCounterexample.variance_pair
#check Rerandomization.FiniteCounterexample.loss_pair
#print axioms Rerandomization.FiniteCounterexample.loss_pair
#check Rerandomization.FiniteCounterexample.Feasible
#print axioms Rerandomization.FiniteCounterexample.Feasible
#check Rerandomization.FiniteCounterexample.adjacent
#print axioms Rerandomization.FiniteCounterexample.adjacent
#check Rerandomization.FiniteCounterexample.four
#print axioms Rerandomization.FiniteCounterexample.four
#check Rerandomization.FiniteCounterexample.unit_gap
#print axioms Rerandomization.FiniteCounterexample.unit_gap
#check Rerandomization.FiniteCounterexample.feasible_iff
#print axioms Rerandomization.FiniteCounterexample.feasible_iff
#check Rerandomization.FiniteCounterexample.Symmetric
#print axioms Rerandomization.FiniteCounterexample.Symmetric
#check Rerandomization.FiniteCounterexample.symmetric_bound
#print axioms Rerandomization.FiniteCounterexample.symmetric_bound
#check Rerandomization.FiniteCounterexample.best
#print axioms Rerandomization.FiniteCounterexample.best
#check Rerandomization.FiniteCounterexample.two
#print axioms Rerandomization.FiniteCounterexample.two
#check Rerandomization.FiniteCounterexample.feasible_values
#print axioms Rerandomization.FiniteCounterexample.feasible_values
#check Rerandomization.FiniteCounterexample.Optimal
#print axioms Rerandomization.FiniteCounterexample.Optimal
#check Rerandomization.FiniteCounterexample.raw_optimal
#print axioms Rerandomization.FiniteCounterexample.raw_optimal
#check Rerandomization.FiniteCounterexample.centered_optimal
#print axioms Rerandomization.FiniteCounterexample.centered_optimal
#check Rerandomization.FiniteCounterexample.minima
#print axioms Rerandomization.FiniteCounterexample.minima
#check Rerandomization.FiniteCounterexample.effect
#print axioms Rerandomization.FiniteCounterexample.effect
#check Rerandomization.FiniteCounterexample.bias
#print axioms Rerandomization.FiniteCounterexample.bias

#check Rerandomization.Gaussian.Joint.eventAt
#print axioms Rerandomization.Gaussian.Joint.eventAt
#check Rerandomization.Gaussian.Joint.LAt
#print axioms Rerandomization.Gaussian.Joint.LAt
#check Rerandomization.Gaussian.Joint.VAt
#print axioms Rerandomization.Gaussian.Joint.VAt
#check Rerandomization.Gaussian.Joint.measurable_eventAt
#print axioms Rerandomization.Gaussian.Joint.measurable_eventAt
#check Rerandomization.Gaussian.Joint.mass_eventAt
#print axioms Rerandomization.Gaussian.Joint.mass_eventAt
#check Rerandomization.Gaussian.Joint.LAt_eq
#print axioms Rerandomization.Gaussian.Joint.LAt_eq
#check Rerandomization.Gaussian.Joint.VAt_eq
#print axioms Rerandomization.Gaussian.Joint.VAt_eq
#check Rerandomization.Gaussian.Joint.ratio_pos_of_mem
#print axioms Rerandomization.Gaussian.Joint.ratio_pos_of_mem
#check Rerandomization.Gaussian.Joint.eventAt_right
#print axioms Rerandomization.Gaussian.Joint.eventAt_right
#check Rerandomization.Gaussian.Joint.eventAt_left
#print axioms Rerandomization.Gaussian.Joint.eventAt_left
#check Rerandomization.Gaussian.Joint.representative_values
#print axioms Rerandomization.Gaussian.Joint.representative_values
#check Rerandomization.Gaussian.Joint.VAt_right
#print axioms Rerandomization.Gaussian.Joint.VAt_right
#check Rerandomization.Gaussian.Joint.VAt_left
#print axioms Rerandomization.Gaussian.Joint.VAt_left
#check Rerandomization.Gaussian.Joint.mp_le_VAt
#print axioms Rerandomization.Gaussian.Joint.mp_le_VAt
#check Rerandomization.Gaussian.Joint.feasible_iff
#print axioms Rerandomization.Gaussian.Joint.feasible_iff
#check Rerandomization.Gaussian.Joint.feasible_eventAt
#print axioms Rerandomization.Gaussian.Joint.feasible_eventAt
#check Rerandomization.Gaussian.Joint.continuousOn_xAt_Icc
#print axioms Rerandomization.Gaussian.Joint.continuousOn_xAt_Icc
#check Rerandomization.Gaussian.Joint.continuous_G_exp
#print axioms Rerandomization.Gaussian.Joint.continuous_G_exp
#check Rerandomization.Gaussian.Joint.continuousOn_LAt
#print axioms Rerandomization.Gaussian.Joint.continuousOn_LAt
#check Rerandomization.Gaussian.Joint.continuousOn_VAt
#print axioms Rerandomization.Gaussian.Joint.continuousOn_VAt

#check Rerandomization.Gaussian.Joint.xAt_contDiffAt
#check Rerandomization.Gaussian.Joint.yAt_contDiffAt
#check Rerandomization.Gaussian.Joint.branch_thresholds
#check Rerandomization.Gaussian.Joint.branch_loss_deriv
#check Rerandomization.Gaussian.Joint.branch_regular
#check Rerandomization.Gaussian.Joint.branch_signs
#check Rerandomization.Gaussian.Joint.branch_directions
#print axioms Rerandomization.Gaussian.Joint.xAt_contDiffAt
#print axioms Rerandomization.Gaussian.Joint.yAt_contDiffAt
#print axioms Rerandomization.Gaussian.Joint.branch_thresholds
#print axioms Rerandomization.Gaussian.Joint.branch_loss_deriv
#print axioms Rerandomization.Gaussian.Joint.branch_regular
#print axioms Rerandomization.Gaussian.Joint.branch_signs
#print axioms Rerandomization.Gaussian.Joint.branch_directions

#check Rerandomization.Gaussian.Joint.floor_ae_iff
#print axioms Rerandomization.Gaussian.Joint.floor_ae_iff
#check Rerandomization.Gaussian.Joint.left_floor_iff
#print axioms Rerandomization.Gaussian.Joint.left_floor_iff
#check Rerandomization.Gaussian.Joint.right_floor_iff
#print axioms Rerandomization.Gaussian.Joint.right_floor_iff
#check Rerandomization.Gaussian.Joint.one_threshold_event
#print axioms Rerandomization.Gaussian.Joint.one_threshold_event
#check Rerandomization.Gaussian.Joint.score_eq_of_ae
#print axioms Rerandomization.Gaussian.Joint.score_eq_of_ae
#check Rerandomization.Gaussian.Joint.interior_ne_unit
#print axioms Rerandomization.Gaussian.Joint.interior_ne_unit
#check Rerandomization.Gaussian.Joint.interior_ne_ellipsoid
#print axioms Rerandomization.Gaussian.Joint.interior_ne_ellipsoid
#check Rerandomization.Gaussian.Joint.two_threshold_iff
#print axioms Rerandomization.Gaussian.Joint.two_threshold_iff
#check Rerandomization.Gaussian.Joint.two_threshold_ne_interior
#print axioms Rerandomization.Gaussian.Joint.two_threshold_ne_interior
