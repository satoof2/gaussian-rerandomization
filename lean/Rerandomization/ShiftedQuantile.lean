module
public import Rerandomization.Duality
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
open MeasureTheory Set Filter
noncomputable section
namespace Rerandomization.ShiftedQuantile
open Duality

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    {A B : Set Ω} {Q R : Ω → ℝ} {t p : ℝ}

theorem cdf_integrable (ν : Measure Ω) [IsFiniteMeasure ν] (Q : Ω → ℝ) (t : ℝ) :
    IntegrableOn (fun s => ν.real {x | Q x ≤ s}) (Ioo 0 t) := by
  have hm : Monotone (fun s => ν.real {x | Q x ≤ s}) :=
    fun _ _ h => measureReal_mono (fun _ hx => le_trans hx h)
  exact (integrable_const (ν.real univ)).mono' hm.measurable.aestronglyMeasurable
    (Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_mono (subset_univ _))

/-- Tonelli on [0,t). The vertical section is [Q x,t), including Q x.
Removing zero in the outer integral uses only Lebesgue nullity. -/
theorem layer_cake (ν : Measure Ω) [IsFiniteMeasure ν] (hq : Measurable Q)
    (hn : ∀ x, 0 ≤ Q x) (t : ℝ) :
    (∫ x, max (t - Q x) 0 ∂ν) = ∫ s in Ioo 0 t, ν.real {x | Q x ≤ s} := by
  classical
  let f := fun (x : Ω) (s : ℝ) => if Q x ≤ s then (1 : ENNReal) else 0
  have hf : Measurable (Function.uncurry f) :=
    Measurable.ite (measurableSet_le (hq.comp measurable_fst) measurable_snd)
      measurable_const measurable_const
  have hx (x : Ω) : (∫⁻ s in Ico 0 t, f x s) = ENNReal.ofReal (max (t - Q x) 0) := by
    have e : f x = (Ici (Q x)).indicator (fun _ => (1 : ENNReal)) := by
      ext s
      simp [f, indicator]
    have hi : Ici (Q x) ∩ Ico 0 t = Ico (Q x) t := by
      ext s
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (hn x).trans h.1, h.2⟩⟩
    rw [e, setLIntegral_indicator measurableSet_Ici, hi, setLIntegral_const,
      one_mul, Real.volume_Ico]
    simp
  have hs (s : ℝ) : (∫⁻ x, f x s ∂ν) = ENNReal.ofReal (ν.real {x | Q x ≤ s}) := by
    have e : (fun x => f x s) = {x | Q x ≤ s}.indicator (fun _ => (1 : ENNReal)) := by
      ext x
      simp [f, indicator]
    rw [e, lintegral_indicator (measurableSet_le hq measurable_const), setLIntegral_const,
      one_mul, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have h := lintegral_lintegral_swap (μ := ν) (ν := volume.restrict (Ico 0 t))
    (f := f) hf.aemeasurable
  simp_rw [hx, hs] at h
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun x => max (t - Q x) 0) (Eventually.of_forall fun x => le_max_right _ _)
        ((measurable_const.sub hq).max measurable_const).aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => measureReal_nonneg)
        (cdf_integrable ν Q t).aestronglyMeasurable,
      Measure.restrict_congr_set Ioo_ae_eq_Ico, h]

variable (h : Quantile ν Q B t p) (ha : MeasurableSet A) (hm : ν.real A = p)
    (iq : Integrable Q ν) (ir : Integrable R ν)
    (mq : Measurable Q) (mr : Measurable R) (nq : ∀ x, 0 ≤ Q x) (nr : ∀ x, 0 ≤ R x)

include h ha hm iq ir mq mr nq nr

theorem decomposition :
    p * (mean ν p A R - mean ν p B Q) =
      (∫ x in Aᶜ, max (t - R x) 0 ∂ν) + (∫ x in A, max (R x - t) 0 ∂ν) +
      ∫ s in Ioo 0 t, ν.real {x | Q x ≤ s} - ν.real {x | R x ≤ s} := by
  have hb : (∫ x, max (t - Q x) 0 ∂ν) = t * p - ∫ x in B, Q x ∂ν := by
    have e : (fun x => max (t - Q x) 0) = B.indicator (fun x => t - Q x) := by
      funext x
      by_cases hx : x ∈ B
      · rw [indicator_of_mem hx, max_eq_left (sub_nonneg.mpr ((h.level x).mp hx))]
      · rw [indicator_of_notMem hx, max_eq_right (sub_nonpos.mpr
          (le_of_not_ge (mt (h.level x).mpr hx)))]
    rw [e, integral_indicator h.measurable, integral_sub (integrable_const t) iq.integrableOn,
      setIntegral_const, h.mass, smul_eq_mul, mul_comm]
  have il : Integrable (fun x => max (t - R x) 0) ν :=
    ((integrable_const t).sub ir).sup (integrable_const 0)
  have iu : Integrable (fun x => max (R x - t) 0) ν :=
    (ir.sub (integrable_const t)).sup (integrable_const 0)
  have ea : (∫ x in A, max (R x - t) 0 ∂ν) - (∫ x in A, max (t - R x) 0 ∂ν) =
      (∫ x in A, R x ∂ν) - p * t := by
    have e : (fun x => max (R x - t) 0 - max (t - R x) 0) = fun x => R x - t := by
      funext x
      rcases le_total (R x) t with hr | hr
      · rw [max_eq_right (sub_nonpos.mpr hr), max_eq_left (sub_nonneg.mpr hr)]
        ring
      · rw [max_eq_left (sub_nonneg.mpr hr), max_eq_right (sub_nonpos.mpr hr), sub_zero]
    rw [← integral_sub iu.integrableOn il.integrableOn, e,
      integral_sub ir.integrableOn (integrable_const t), setIntegral_const, hm, smul_eq_mul]
  unfold mean
  rw [integral_sub (cdf_integrable ν Q t) (cdf_integrable ν R t),
      ← layer_cake ν mq nq, ← layer_cake ν mr nr, hb, setIntegral_compl ha il,
      mul_sub, mul_div_cancel₀ _ h.pos.ne', mul_div_cancel₀ _ h.pos.ne']
  linarith

theorem cdf_gap_le :
    (∫ s in Ioo 0 t, ν.real {x | Q x ≤ s} - ν.real {x | R x ≤ s}) ≤
      p * (mean ν p A R - mean ν p B Q) := by
  rw [decomposition h ha hm iq ir mq mr nq nr]
  exact le_add_of_nonneg_left (add_nonneg
    (integral_nonneg fun _ => le_max_right _ _) (integral_nonneg fun _ => le_max_right _ _))

theorem mean_le
    (hc : ∀ s ∈ Ioo 0 t, ν.real {x | R x ≤ s} ≤ ν.real {x | Q x ≤ s}) :
    mean ν p B Q ≤ mean ν p A R := by
  have he := cdf_gap_le h ha hm iq ir mq mr nq nr
  have hz := le_trans (setIntegral_nonneg measurableSet_Ioo
    (fun s hs => sub_nonneg.mpr (hc s hs))) he
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hz h.pos)

theorem mean_lt (ht : 0 < t)
    (hc : ∀ s ∈ Ioo 0 t, ν.real {x | R x ≤ s} < ν.real {x | Q x ≤ s}) :
    mean ν p B Q < mean ν p A R := by
  have he := cdf_gap_le h ha hm iq ir mq mr nq nr
  have hi : IntegrableOn (fun s => ν.real {x | Q x ≤ s} - ν.real {x | R x ≤ s})
      (Ioo 0 t) := (cdf_integrable ν Q t).sub (cdf_integrable ν R t)
  have hz : 0 < p * (mean ν p A R - mean ν p B Q) := by
    refine lt_of_lt_of_le ?_ he
    apply (setIntegral_pos_iff_support_of_nonneg_ae _ hi).mpr
    · rw [inter_eq_self_of_subset_right (fun s hs => (sub_pos.mpr (hc s hs)).ne')]
      rw [Real.volume_Ioo, sub_zero]
      exact ENNReal.ofReal_pos.mpr ht
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact (sub_pos.mpr (hc s hs)).le
  exact sub_pos.mp (pos_of_mul_pos_right hz h.pos.le)

omit ir mq mr nq nr in
theorem mean_eq_iff (ht : ∀ᵐ x ∂ν, Q x ≠ t) :
    mean ν p A Q = mean ν p B Q ↔ A =ᵐ[ν] B := by
  constructor
  · intro he
    apply ae_eq_of_gap_zero ha h.measurable iq ht
    have e := h.mean_sub ha hm iq
    rw [he, sub_self, eq_div_iff h.pos.ne', zero_mul] at e
    exact e.symm
  · intro he
    unfold mean
    rw [setIntegral_congr_set he]

end Rerandomization.ShiftedQuantile
