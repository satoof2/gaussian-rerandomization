module
public import Rerandomization.MomentBoundary
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology

namespace Rerandomization.MomentBoundary

variable {m : ℕ}

theorem continuousOn_q (hm : 1 ≤ m) : ContinuousOn (q m) (Ici 0) := by
  intro r hr
  rcases (mem_Ici.mp hr).eq_or_lt with e | h
  · subst r
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, q_zero]
    exact lower_limit hm
  · have hc := (hasDerivAt_twice_weighted (m := m) h).continuousAt.div_const 2
    unfold q
    simpa [mul_div_cancel_left₀] using hc.continuousWithinAt (s := Ici 0)

private theorem primitive_bound {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0))
    {r : ℝ} (hr : 0 ≤ r) :
    ‖∫ x in (0:ℝ)..r, f x‖ ≤ ∫ x in Ioi (0:ℝ), ‖f x‖ := by
  rw [intervalIntegral.integral_of_le hr]
  exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_set hf.norm
    (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun _ hx => hx.1))

/-- A global bound from the two integrable kernels and the truncated identity. -/
def qBound (m : ℕ) : ℝ :=
  ((m : ℝ) * (∫ x in Ioi (0:ℝ), ‖density m x‖) + ∫ x in Ioi (0:ℝ), ‖q m x‖) / 2

theorem qBound_nonneg (m : ℕ) : 0 ≤ qBound m := by
  unfold qBound
  exact div_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (integral_nonneg fun _ => norm_nonneg _)) (integral_nonneg fun _ => norm_nonneg _))
    (by norm_num)

theorem norm_q_le (hm : 1 ≤ m) {r : ℝ} (hr : 0 ≤ r) : ‖q m r‖ ≤ qBound m := by
  have hc : ‖C m r‖ ≤ ∫ x in Ioi (0:ℝ), ‖density m x‖ :=
    primitive_bound (integrable_density hm) hr
  have hj : ‖J m r‖ ≤ ∫ x in Ioi (0:ℝ), ‖q m x‖ :=
    primitive_bound (f := q m) (integrable_weighted m) hr
  have e : 2 * q m r = (m : ℝ) * C m r - J m r := by rw [truncated hm hr]; ring
  have h := norm_sub_le ((m : ℝ) * C m r) (J m r)
  rw [← e, norm_mul, norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg m),
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
  unfold qBound
  linarith only [h, hj, mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) m)]

theorem J_sub_le (hm : 1 ≤ m) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    |J m r - J m s| ≤ qBound m * |r - s| := by
  have hi (t : ℝ) (ht : 0 ≤ t) : IntervalIntegrable (q m) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
      ((integrable_weighted m).mono_set Ioc_subset_Ioi_self)
  unfold J
  rw [intervalIntegral.integral_interval_sub_left (hi r hr) (hi s hs), ← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun x hx =>
    norm_q_le hm ((le_min hs hr).trans hx.1.le)

theorem cap_sub_le (a b a' b' : ℝ) :
    |cap a b - cap a' b'| ≤ max |a - a'| |b - b'| := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ (abs_min_sub_min_le_max _ _ _ _))
  rw [sub_self, abs_zero]
  exact (abs_nonneg _).trans (le_max_left _ _)

theorem J_cap_lip_left (hm : 1 ≤ m) (X b : ℝ) :
    LipschitzWith (Real.nnabs (qBound m)) (fun x => J m (cap (x - X) b)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x x'
  simp only [Real.dist_eq, Real.coe_nnabs, abs_of_nonneg (qBound_nonneg m)]
  refine (J_sub_le hm (le_max_left _ _) (le_max_left _ _)).trans
    (mul_le_mul_of_nonneg_left ?_ (qBound_nonneg m))
  simpa only [sub_sub_sub_cancel_right, sub_self, abs_zero, cap, max_eq_left (abs_nonneg (x - x'))]
    using cap_sub_le (x - X) b (x' - X) b

theorem J_cap_lip_right (hm : 1 ≤ m) {w : ℝ} (hw : 0 < w) (a Y : ℝ) :
    LipschitzWith (Real.nnabs (qBound m / w)) (fun y => J m (cap a ((y - Y) / w))) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro y y'
  simp only [Real.dist_eq, Real.coe_nnabs, abs_of_nonneg (div_nonneg (qBound_nonneg m) hw.le)]
  have e : qBound m / w * |y - y'| = qBound m * (|y - y'| / w) := by ring
  rw [e]
  refine (J_sub_le hm (le_max_left _ _) (le_max_left _ _)).trans
    (mul_le_mul_of_nonneg_left ?_ (qBound_nonneg m))
  simpa only [sub_self, abs_zero, cap, max_eq_right (div_nonneg (abs_nonneg (y - y')) hw.le), ← sub_div,
    sub_sub_sub_cancel_right, abs_div, abs_of_pos hw]
    using cap_sub_le a ((y - Y) / w) a ((y' - Y) / w)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {a b : Ω → ℝ}

private theorem integrable_primitive_cap {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0))
    (ha : Measurable a) (hb : Measurable b) :
    Integrable (fun z => ∫ r in (0:ℝ)..cap (a z) (b z), f r) μ := by
  have hc : Measurable (fun z => cap (a z) (b z)) := measurable_const.max (ha.min hb)
  have he (z : Ω) :
      (∫ r in (0:ℝ)..cap (a z) (b z), f r) =
        ∫ r in (0:ℝ)..cap (a z) (b z), f r ∂volume.restrict (Ioi 0) := by
    have hr : 0 ≤ cap (a z) (b z) := le_max_left _ _
    rw [intervalIntegral.integral_of_le hr, intervalIntegral.integral_of_le hr,
      Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self]
  refine (integrable_const (∫ x in Ioi (0:ℝ), ‖f x‖)).mono' ?_
    (Eventually.of_forall fun z => primitive_bound hf (le_max_left _ _))
  simp_rw [he]
  exact ((Integrable.continuous_primitive hf 0).measurable.comp hc).aestronglyMeasurable

theorem integrable_C_cap (hm : 1 ≤ m) (ha : Measurable a) (hb : Measurable b) :
    Integrable (fun z => C m (cap (a z) (b z))) μ :=
  integrable_primitive_cap (integrable_density hm) ha hb

theorem integrable_J_cap (_hm : 1 ≤ m) (ha : Measurable a) (hb : Measurable b) :
    Integrable (fun z => J m (cap (a z) (b z))) μ :=
  integrable_primitive_cap (f := q m) (integrable_weighted m) ha hb

theorem integrable_q_cap (hm : 1 ≤ m) (ha : Measurable a) (hb : Measurable b) :
    Integrable (fun z => q m (cap (a z) (b z))) μ := by
  have hc : Measurable (fun z => cap (a z) (b z)) := measurable_const.max (ha.min hb)
  have hi : Measurable (fun z => (⟨cap (a z) (b z), le_max_left _ _⟩ : Ici (0:ℝ))) :=
    hc.subtype_mk
  have hq := continuousOn_iff_continuous_domRestrict.mp (continuousOn_q hm)
  exact (integrable_const (qBound m)).mono' (hq.measurable.comp hi).aestronglyMeasurable
    (Eventually.of_forall fun _ => norm_q_le hm (le_max_left _ _))

theorem integrable_active (hm : 1 ≤ m) (ha : Measurable a) (hb : Measurable b) :
    Integrable (fun z => active m (a z) (b z)) μ := by
  have hs : MeasurableSet {z | 0 < a z ∧ a z < b z} :=
    (measurableSet_lt measurable_const ha).inter (measurableSet_lt ha hb)
  refine ((integrable_q_cap hm ha hb).indicator hs).congr (Eventually.of_forall fun z => ?_)
  by_cases h : 0 < a z ∧ a z < b z
  · simp [indicator, active, h, cap, min_eq_left h.2.le, max_eq_right h.1.le]
  · simp [indicator, active, h]

end Rerandomization.MomentBoundary
