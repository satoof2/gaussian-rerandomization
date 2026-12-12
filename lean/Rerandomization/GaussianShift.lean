module

public import Rerandomization.GaussianInterval

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Classical ENNReal

namespace Rerandomization.Gaussian
open Ellipsoid

private theorem slice (b : ℝ) {w t : ℝ} (hw : 0 < w) (ht : 0 ≤ t) :
    {x : ℝ | w * (x - b)^2 ≤ t} = Icc (b - √(t/w)) (b + √(t/w)) := by
  ext x
  simp only [mem_ofPred_eq, mem_Icc, mul_comm w, ← le_div_iff₀ hw,
    Real.sq_le (div_nonneg ht hw.le)]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

private theorem slice_cmp (b t : ℝ) {w : ℝ} (hw : 0 < w) :
    standard {x : ℝ | w * (x - b)^2 ≤ t} ≤ standard {x : ℝ | w * (x - 0)^2 ≤ t} ∧
    (b ≠ 0 → 0 < t →
    standard {x : ℝ | w * (x - b)^2 ≤ t} < standard {x : ℝ | w * (x - 0)^2 ≤ t}) := by
  rcases lt_or_ge t 0 with h | h
  · have he (c : ℝ) : {x : ℝ | w * (x - c)^2 ≤ t} = ∅ :=
      eq_empty_of_forall_notMem fun x => not_le.mpr (h.trans_le (mul_nonneg hw.le (sq_nonneg _)))
    rw [he, he]
    exact ⟨le_rfl, fun _ ht => (h.asymm ht).elim⟩
  rw [slice b hw h, slice 0 hw h, zero_sub, zero_add]
  exact ⟨interval_le _ _, fun hb ht => interval_lt hb (Real.sqrt_pos.mpr (div_pos ht hw))⟩

variable {ι : Type} [Fintype ι]

def shiftMass (w a : ι → ℝ) (s : ℝ) : ℝ≥0∞ :=
  iid standard ι {x | Q w (x - a) ≤ s}

private def residual (w a : ι → ℝ) (i : ι) (s : ℝ) (y : {j // j ≠ i} → ℝ) :=
  s - Q (fun j : {j // j ≠ i} => w j.val) (y - fun j => a j.val)

private def window {α : Type} (g : α → ℝ) (v b : ℝ) :=
  {z : α × ℝ | v * (z.2 - b)^2 ≤ g z.1}

private theorem window_meas {α : Type} [MeasurableSpace α] {g : α → ℝ} (hg : Measurable g)
    (v b : ℝ) : MeasurableSet (window g v b) :=
  measurableSet_le (by fun_prop) (hg.comp measurable_fst)

private theorem residual_cont (w a : ι → ℝ) (i : ι) (s : ℝ) :
    Continuous (residual w a i s) :=
  continuous_const.sub ((continuous_Q _).comp (continuous_id.sub continuous_const))

private theorem split_mass (w a c : ι → ℝ) (i : ι) (s : ℝ)
    (hc : ∀ j, j ≠ i → c j = a j) :
    shiftMass w c s = ((iid standard {j // j ≠ i}).prod standard)
      (window (residual w a i s) (w i) (c i)) := by
  let P := fun j => j ≠ i
  let k : {j // ¬ P j} := ⟨i, not_not.mpr rfl⟩
  have hs := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => standard) P
  have he := measurePreserving_eval (fun _ : {j // ¬ P j} => standard) k
  have hm := ((MeasurePreserving.id (iid standard (Subtype P))).prod he).comp hs
  rw [← hm.measure_preimage (window_meas (residual_cont w a i s).measurable
    (w i) (c i)).nullMeasurableSet]
  unfold shiftMass
  congr 1
  ext x
  change Q w (x - c) ≤ s ↔ w i * (x i - c i)^2 ≤ residual w a i s (fun j => x j.val)
  unfold residual Q
  rw [← Fintype.sum_subtype_add_sum_subtype P (fun j => w j * (x - c) j ^ 2)]
  rw [Fintype.sum_eq_single k]
  · simp only [Pi.sub_apply, le_sub_iff_add_le', show ∀ j : Subtype P, c j.val = a j.val
      from fun j => hc _ j.property, k]
    rfl
  · intro j hj
    exact (hj (Subtype.ext (not_not.mp j.property))).elim

/-- Reset just one coordinate. The remaining product can be empty. -/
theorem shift_step {w a c : ι → ℝ} {i : ι} (hw : 0 < w i)
    (hc : ∀ j, j ≠ i → c j = a j) (hi : c i = 0) (s : ℝ) :
    shiftMass w a s ≤ shiftMass w c s ∧
    (a i ≠ 0 → 0 < s → shiftMass w a s < shiftMass w c s) := by
  let g := residual w a i s
  let μ := iid standard {j // j ≠ i}
  let f := fun (b : ℝ) (y : {j // j ≠ i} → ℝ) =>
    standard (Prod.mk y ⁻¹' window g (w i) b)
  have hg : Continuous g := residual_cont _ _ _ _
  have hm := window_meas hg.measurable (w i)
  have eq (b : ℝ) : (μ.prod standard) (window g (w i) b) = ∫⁻ y, f b y ∂μ :=
    Measure.prod_apply (hm b)
  rw [split_mass w a a i s (fun _ _ => rfl), split_mass w a c i s hc, hi, eq, eq]
  have hle : f (a i) ≤ f 0 := fun y => (slice_cmp _ (g y) hw).1
  refine ⟨lintegral_mono hle, fun ha hs => lt_of_not_ge fun hrev => ?_⟩
  have hf : (∫⁻ y, f (a i) y ∂μ) ≠ ∞ := by
    rw [← eq]
    exact measure_ne_top _ _
  have hae : ∀ᵐ y ∂μ, f (a i) y = f 0 y :=
    ae_eq_of_ae_le_of_lintegral_le (Filter.Eventually.of_forall hle) hf
      (measurable_measure_prodMk_left (hm 0)).aemeasurable hrev
  have hp : 0 < μ {y | 0 < g y} := by
    apply open_pos (isOpen_lt continuous_const hg)
    refine ⟨fun j => a j.val, ?_⟩
    simpa [g, residual, Q] using hs
  exact hp.ne' (measure_mono_null (fun y hy => (slice_cmp (a i) (g y) hw).2 ha hy |>.ne)
    (ae_iff.mp hae))

variable {w : ι → ℝ}

theorem shift_le (hw : ∀ i, 0 < w i) (a : ι → ℝ) (s : ℝ) :
    shiftMass w a s ≤ shiftMass w 0 s := by
  suffices ∀ S : Finset ι, ∀ b : ι → ℝ, (∀ j, j ∉ S → b j = 0) →
      shiftMass w b s ≤ shiftMass w 0 s from this Finset.univ a (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro b hb
    have he : b = 0 := funext fun j => hb j (by simp)
    exact he ▸ le_rfl
  | @insert i S _ ih =>
    intro b hb
    let c := Function.update b i 0
    have step := shift_step (a := b) (c := c) (hw i)
      (fun _ hj => Function.update_of_ne hj _ _) (Function.update_self ..) s
    apply step.1.trans (ih c ?_)
    intro j hj
    by_cases h : j = i
    · simp [c, h]
    · rw [show c j = b j from Function.update_of_ne h _ _]
      exact hb j (by simp [h, hj])

theorem shift_lt (hw : ∀ i, 0 < w i) {a : ι → ℝ} (ha : a ≠ 0) {s : ℝ} (hs : 0 < s) :
    shiftMass w a s < shiftMass w 0 s := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  let c := Function.update a i 0
  have step := shift_step (a := a) (c := c) (hw i)
    (fun _ hj => Function.update_of_ne hj _ _) (Function.update_self ..) s
  exact (step.2 hi hs).trans_le (shift_le hw c s)

variable {n : ι → ℕ}

theorem form_shift_le (hw : ∀ i, 0 < w i) (a : BlockCoord n → ℝ) (s : ℝ) :
    (law n).real {x | form n w (x - a) ≤ s} ≤ (law n).real {x | form n w x ≤ s} := by
  rw [form_eq]
  have h := shift_le (fun j : BlockCoord n => hw j.1) a s
  unfold shiftMass at h
  simp only [sub_zero] at h
  exact ENNReal.toReal_mono (measure_ne_top _ _) h

theorem form_shift_lt (hw : ∀ i, 0 < w i) {a : BlockCoord n → ℝ} (ha : a ≠ 0)
    {s : ℝ} (hs : 0 < s) :
    (law n).real {x | form n w (x - a) ≤ s} < (law n).real {x | form n w x ≤ s} := by
  rw [form_eq]
  have h := shift_lt (fun j : BlockCoord n => hw j.1) ha hs
  unfold shiftMass at h
  simp only [sub_zero] at h
  exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr h

end Rerandomization.Gaussian
