module

public import Rerandomization.GaussianMain
public import Rerandomization.GaussianShift
public import Rerandomization.ShiftedQuantile
public import Rerandomization.CenteredTrace

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Rerandomization.Gaussian
open Duality

variable {ι : Type} [Fintype ι] {n : ι → ℕ} {w : ι → ℝ} {p t : ℝ}
    {A B : Set (BlockCoord n → ℝ)} {a : BlockCoord n → ℝ}

private theorem form_meas (n : ι → ℕ) (w : ι → ℝ) : Measurable (form n w) := by
  rw [form_eq]
  exact (continuous_Q _).measurable

private theorem form_nonneg (hw : ∀ i, 0 < w i) (x : BlockCoord n → ℝ) :
    0 ≤ form n w x :=
  Finset.sum_nonneg fun i _ =>
    mul_nonneg (hw i).le (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem form_quantile [Nonempty ι] (hn : ∀ i, 0 < n i) (hw : ∀ i, 0 < w i)
    (hp : p ∈ Ioo (0:ℝ) 1) :
    ∃ t > 0, Quantile (law n) (form n w) {x | form n w x ≤ t} t p := by
  obtain ⟨s, hs, he⟩ := quantile hn hw hp
  exact ⟨s, hs, hp.1, measurableSet_le (form_meas n w) measurable_const, he, fun _ => Iff.rfl⟩

section
variable (hw : ∀ i, 0 < w i) (h : Quantile (law n) (form n w) B t p)
    (ha : MeasurableSet A) (hm : (law n).real A = p)

include hw h ha hm in
theorem shift_mean_le (a : BlockCoord n → ℝ) :
    mean (law n) p B (form n w) ≤ mean (law n) p A (fun x => form n w (x - a)) :=
  ShiftedQuantile.mean_le h ha hm (integrable_form w) (integrable_shift_form w a)
    (form_meas n w) ((form_meas n w).comp (measurable_id.sub measurable_const))
    (form_nonneg hw) (fun x => form_nonneg hw (x - a)) (fun s _ => form_shift_le hw a s)

include hw h ha hm in
theorem shift_mean_lt (ht : 0 < t) (hne : a ≠ 0) :
    mean (law n) p B (form n w) < mean (law n) p A (fun x => form n w (x - a)) :=
  ShiftedQuantile.mean_lt h ha hm (integrable_form w) (integrable_shift_form w a)
    (form_meas n w) ((form_meas n w).comp (measurable_id.sub measurable_const))
    (form_nonneg hw) (fun x => form_nonneg hw (x - a)) ht
    (fun _ hs => form_shift_lt hw hne hs.1)

variable [Nonempty ι] (hn : ∀ i, 0 < n i)

include hn hw h ha hm in
theorem shift_mean_eq_iff (ht : 0 < t) (a : BlockCoord n → ℝ) :
    mean (law n) p A (fun x => form n w (x - a)) = mean (law n) p B (form n w) ↔
      a = 0 ∧ A =ᵐ[law n] B := by
  by_cases hz : a = 0
  · subst a
    simpa only [sub_zero, true_and, eq_self] using
      (ShiftedQuantile.mean_eq_iff h ha hm (integrable_form w) (form_null hn hw t))
  · exact iff_of_false (shift_mean_lt hw h ha hm ht hz).ne' (fun e => hz e.1)

omit [Nonempty ι] in
include hw h ha hm in
theorem quantile_le_trace :
    mean (law n) p B (form n w) ≤ ∑ i, w i * blockTrace p A i := by
  rw [← centered_form_mean h.pos hm]
  exact shift_mean_le hw h ha hm _

include hn hw h ha hm in
theorem trace_eq_quantile_iff (ht : 0 < t) :
    (∑ i, w i * blockTrace p A i) = mean (law n) p B (form n w) ↔ A =ᵐ[law n] B := by
  rw [← centered_form_mean h.pos hm, shift_mean_eq_iff hw h ha hm hn ht]
  refine ⟨And.right, fun e => ⟨?_, e⟩⟩
  funext j
  change mean (law n) p A (fun x => x j) = 0
  unfold mean
  rw [setIntegral_congr_set e]
  apply centered h.measurable _ p j
  intro x
  rw [h.level, h.level]
  simp only [form, even]

end

variable [Nonempty ι] (hn : ∀ i, 0 < n i) (hw : ∀ i, 0 < w i) (hp : p ∈ Ioo (0:ℝ) 1)

theorem ball_variance :
    let D := model hn hw hp
    V p (D.B D.b) = D.mp := by
  let D := model hn hw hp
  exact (D.variance D.b).trans (D.radial (model_radialLaw hn hw hp)).2

/-- A lower and upper bound on the centered trace, with rigidity at the lower bound. -/
theorem all_trace_bounds (ha : MeasurableSet A) (hm : (law n).real A = p) :
    let D := model hn hw hp
    D.dim * D.mp ≤ ∑ i, blockTrace p A i ∧
    (∑ i, blockTrace p A i) ≤ D.dim * V p A ∧
    ((∑ i, blockTrace p A i) = D.dim * D.mp ↔ A =ᵐ[law n] D.B D.b) := by
  let D := model hn hw hp
  have he : form n (fun _ => 1) = D.X := by
    funext x
    change form n _ x = ∑ i, block n i x
    simp only [form, one_mul]
  have hq : Quantile (law n) (form n (fun _ => 1)) (D.B D.b) D.q p := by
    rw [he]
    exact D.ball_quantile
  have ht : 0 < D.q := div_pos (D.ht D.b) (D.geom.pos D.hi)
  have hw1 : ∀ _ : ι, (0:ℝ) < 1 := fun _ => one_pos
  have hl := quantile_le_trace hw1 hq ha hm
  have hu := trace_eq_quantile_iff hw1 hq ha hm hn ht
  have hb : mean (law n) p (D.B D.b) (form n (fun _ => 1)) = D.dim * D.mp := by
    rw [he, ← (D.radial (model_radialLaw hn hw hp)).2]
    exact D.ball_trace
  simp only [hb, one_mul] at hl hu
  exact ⟨hl, sum_blockTrace_le p A, hu⟩

omit [Nonempty ι] in
theorem V_congr (p : ℝ) (e : A =ᵐ[law n] B) : V p A = V p B := by
  have he : covariance p A = covariance p B := by
    funext i j
    simp only [covariance, coordMean, mean, setIntegral_congr_set e]
  rw [V, V, he]

theorem mp_le_V (ha : MeasurableSet A) (hm : (law n).real A = p) :
    (model hn hw hp).mp ≤ V p A := by
  obtain ⟨hl, hu, _⟩ := all_trace_bounds hn hw hp ha hm
  exact le_of_mul_le_mul_left (hl.trans hu) (model hn hw hp).dim_pos

theorem all_feasible_iff (τ : ℝ) :
    (∃ A : Set (BlockCoord n → ℝ), MeasurableSet A ∧ (law n).real A = p ∧ V p A ≤ τ) ↔
      (model hn hw hp).mp ≤ τ := by
  let D := model hn hw hp
  constructor
  · rintro ⟨A, ha, hm, hv⟩
    exact (mp_le_V hn hw hp ha hm).trans hv
  · intro hτ
    exact ⟨D.B D.b, D.ball_quantile.measurable, D.ball_quantile.mass,
      (ball_variance hn hw hp).trans_le hτ⟩

theorem feasible_at_mp_iff (ha : MeasurableSet A) (hm : (law n).real A = p) :
    let D := model hn hw hp
    V p A ≤ D.mp ↔ A =ᵐ[law n] D.B D.b := by
  let D := model hn hw hp
  obtain ⟨hl, hu, he⟩ := all_trace_bounds hn hw hp ha hm
  constructor
  · intro hv
    exact he.mp (le_antisymm (hu.trans (mul_le_mul_of_nonneg_left hv D.dim_pos.le)) hl)
  · intro e
    exact ((V_congr p e).trans (ball_variance hn hw hp)).le

end Rerandomization.Gaussian
