module

public import Rerandomization.MomentBoundary

public section

namespace Rerandomization.MomentBoundary

open Real

/-- Multiplying the chi-square density by the radius squared
shifts its degrees of freedom by two. The endpoint zero has measure zero. -/
theorem ballMoment (d : ℕ) (hd : 0 < d) (q : ℝ) (hq : 0 ≤ q) :
    J d q = (d : ℝ) * C (d + 2) q := by
  unfold J C
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_Ioo_of_le hq
  intro r hr
  have h : 0 < (d : ℝ) / 2 := by positivity
  have shift : ((↑(d + 2 : ℕ) : ℝ) / 2) = (d : ℝ) / 2 + 1 := by push_cast; ring
  change MomentBoundary.q d r = (d : ℝ) * density (d + 2) r
  unfold MomentBoundary.q density ProbabilityTheory.gammaPDFReal
  rw [shift, ite_eq_left hr.1.le, ite_eq_left hr.1.le, add_sub_cancel_right,
    Real.Gamma_add_one h.ne', Real.rpow_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0),
    Real.rpow_sub_one hr.1.ne']
  have hg := Real.Gamma_pos_of_pos h
  have hr' := hr.1
  field_simp

end Rerandomization.MomentBoundary
