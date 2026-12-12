module

public import Rerandomization.AllFeasibility

@[expose] public section
open MeasureTheory Set
namespace Rerandomization.Gaussian
open Duality Calibration

variable {ι : Type} [Fintype ι] {n : ι → ℕ} {w : ι → ℝ} {t s p : ℝ}
    {B C : Set (BlockCoord n → ℝ)}

/-- Equal positive mass determines both the threshold and the closed sublevel set. -/
theorem form_quantile_unique [Nonempty ι] (hn : ∀ i, 0 < n i) (hw : ∀ i, 0 < w i)
    (h : Quantile (law n) (form n w) B t p)
    (h₂ : Quantile (law n) (form n w) C s p) : t = s ∧ B = C := by
  classical
  have data {D : Set (BlockCoord n → ℝ)} {r : ℝ}
      (q : Quantile (law n) (form n w) D r p) :
      0 < r ∧ cdf (law n) (form n w) r = p := by
    have hd : {x | form n w x ≤ r} = D := Set.ext fun x => (q.level x).symm
    refine ⟨?_, by rw [cdf, hd, q.mass]⟩
    by_contra! hr
    have he : ∀ᵐ x ∂law n, x ∉ D := by
      filter_upwards [form_null hn hw 0] with x hx
      have hnz : 0 ≤ form n w x := Finset.sum_nonneg fun i _ =>
        mul_nonneg (hw i).le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      exact fun hxD => hx (le_antisymm (((q.level x).mp hxD).trans hr) hnz)
    apply q.pos.ne'
    rw [← q.mass, measureReal_eq_zero_iff (measure_ne_top _ _)]
    simpa using ae_iff.mp he
  have : (law n).IsOpenPosMeasure := product_support
  have strict : StrictMonoOn (cdf (law n) (form n w)) (Ioi 0) := by
    apply strict_cdf (by rw [form_eq]; exact continuous_Q _)
    intro r hr
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨x, hx⟩ := (geometry hn hw).axis i _ (div_pos hr (hw i))
    exact ⟨x, by simp [form, hx, mul_ite, mul_div_cancel₀ _ (hw i).ne']⟩
  have e := strict.injOn (data h).1 (data h₂).1 ((data h).2.trans (data h₂).2.symm)
  exact ⟨e, Set.ext fun x => by rw [h.level, h₂.level, e]⟩

end Rerandomization.Gaussian
