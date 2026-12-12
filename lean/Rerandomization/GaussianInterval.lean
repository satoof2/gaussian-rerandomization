module

public import Rerandomization.Gaussian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
namespace Rerandomization.Gaussian

attribute [local instance] atomless

theorem interval_neg (b r : ℝ) :
    standard (Icc (-b - r) (-b + r)) = standard (Icc (b - r) (b + r)) := by
  rw [← neg_preserving.measure_preimage measurableSet_Icc.nullMeasurableSet
    (s := Icc (b - r) (b + r))]
  congr 1
  ext x
  simp only [mem_preimage, mem_Icc]
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

theorem interval_zero (b : ℝ) : standard (Icc (b - 0) (b + 0)) = 0 := by
  simp

theorem interval_empty (b : ℝ) {r : ℝ} (hr : r < 0) :
    standard (Icc (b - r) (b + r)) = 0 := by
  rw [Icc_eq_empty_of_lt (by linarith), measure_empty]

theorem interval_real (b : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (standard (Icc (b - r) (b + r))).toReal =
      ∫ x in (b - r)..(b + r), gaussianPDFReal 0 1 x := by
  rw [standard, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _)),
    intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]

theorem interval_abs (b r : ℝ) :
    standard (Icc (|b| - r) (|b| + r)) = standard (Icc (b - r) (b + r)) := by
  rcases le_total 0 b with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, interval_neg]

/-- Oriented intervals allow the two windows to be disjoint. -/
theorem interval_gap (b : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (standard (Icc (-r) r)).toReal - (standard (Icc (b - r) (b + r))).toReal =
      (∫ u in (0 : ℝ)..|b|, gaussianPDFReal 0 1 (u + -r)) -
       ∫ u in (0 : ℝ)..|b|, gaussianPDFReal 0 1 (u + r) := by
  have h := interval_real 0 hr
  simp only [zero_sub, zero_add] at h
  have hi := integrable_gaussianPDFReal 0 1
  rw [← interval_abs b r, h, interval_real _ hr,
    intervalIntegral.integral_interval_sub_interval_comm
      hi.intervalIntegrable hi.intervalIntegrable hi.intervalIntegrable,
    intervalIntegral.integral_comp_add_right, intervalIntegral.integral_comp_add_right]
  simp only [zero_add, sub_eq_add_neg]

theorem interval_lt {b r : ℝ} (hb : b ≠ 0) (hr : 0 < r) :
    standard (Icc (b - r) (b + r)) < standard (Icc (-r) r) := by
  have hd (u : ℝ) (hu : 0 < u) :
      gaussianPDFReal 0 1 (u + r) < gaussianPDFReal 0 1 (u + -r) := by
    simp only [gaussianPDFReal, NNReal.coe_one, sub_zero]
    apply mul_lt_mul_of_pos_left _ (by positivity)
    apply Real.exp_lt_exp.mpr
    nlinarith [mul_pos hu hr]
  apply (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [← sub_pos, interval_gap _ hr.le, sub_pos]
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (abs_pos.mpr hb)
  · unfold gaussianPDFReal
    fun_prop
  · unfold gaussianPDFReal
    fun_prop
  · exact fun u hu => (hd u hu.1).le
  · exact ⟨|b|, right_mem_Icc.mpr (abs_nonneg b), hd _ (abs_pos.mpr hb)⟩

theorem interval_le (b r : ℝ) :
    standard (Icc (b - r) (b + r)) ≤ standard (Icc (-r) r) := by
  by_cases hb : b = 0
  · simp [hb]
  rcases lt_trichotomy r 0 with hr | hr | hr
  · rw [interval_empty b hr]
    exact bot_le
  · rw [hr, interval_zero]
    exact bot_le
  · exact (interval_lt hb hr).le

theorem interval_eq_iff (b r : ℝ) :
    standard (Icc (b - r) (b + r)) = standard (Icc (-r) r) ↔ b = 0 ∨ r ≤ 0 := by
  constructor
  · contrapose!
    exact fun h => (interval_lt h.1 h.2).ne
  · rintro (rfl | hr)
    · simp
    rcases hr.eq_or_lt with rfl | h
    · simp
    · rw [interval_empty b h, Icc_eq_empty_of_lt (by linarith), measure_empty]

end Rerandomization.Gaussian
