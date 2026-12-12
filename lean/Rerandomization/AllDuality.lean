module

public import Rerandomization.FormQuantileUnique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace Rerandomization.Gaussian
open Duality Calibration

variable {ι : Type} [Fintype ι] {n : ι → ℕ} {w u : ι → ℝ} {p t τ c : ℝ}
    {A B : Set (BlockCoord n → ℝ)}

/-- Equation (6) before using feasibility or the quantile property. -/
theorem all_decomposition (p τ : ℝ) (A B : Set (BlockCoord n → ℝ)) (w u : ι → ℝ) :
    mean (law n) p A (form n w) - form n w (coordMean p A) -
      bound (law n) p B (form n (w + u)) n u τ =
    ((∑ i, (w + u) i * blockTrace p A i) - mean (law n) p B (form n (w + u))) +
      ∑ i, u i * ((n i : ℝ) * τ - blockTrace p A i) := by
  rw [← weighted_blockTrace]
  unfold bound
  simp only [Pi.add_apply, add_mul, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.mul_sum]
  have e : ∑ i, u i * ((n i : ℝ) * τ) = ∑ i, τ * ((n i : ℝ) * u i) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  ring

section
variable (hw : ∀ i, 0 < w i) (hu : ∀ i, 0 ≤ u i)
    (h : Quantile (law n) (form n (w + u)) B t p)
    (ha : MeasurableSet A) (hm : (law n).real A = p) (hv : V p A ≤ τ)

include hw hu h ha hm hv in
theorem all_lower_bound :
    bound (law n) p B (form n (w + u)) n u τ ≤
      mean (law n) p A (form n w) - form n w (coordMean p A) := by
  rw [← sub_nonneg, all_decomposition]
  exact add_nonneg (sub_nonneg.mpr (quantile_le_trace
    (w := w + u) (fun i => add_pos_of_pos_of_nonneg (hw i) (hu i)) h ha hm))
    (trace_slack_nonneg hv hu)

variable [Nonempty ι] (hn : ∀ i, 0 < n i) (hp : p ∈ Ioo (0:ℝ) 1)

include hw hu h ha hm hv hn in
theorem all_eq_of_attain (ht : 0 < t)
    (he : mean (law n) p A (form n w) - form n w (coordMean p A) =
      bound (law n) p B (form n (w + u)) n u τ) :
    A =ᵐ[law n] B := by
  have hpos : ∀ i, 0 < (w + u) i := fun i => add_pos_of_pos_of_nonneg (hw i) (hu i)
  apply (trace_eq_quantile_iff hpos h ha hm hn ht).mp
  have e := all_decomposition p τ A B w u
  rw [he, sub_self] at e
  exact le_antisymm (by linarith only [e, trace_slack_nonneg hv hu])
    (quantile_le_trace hpos h ha hm)

end

variable [Nonempty ι] (hn : ∀ i, 0 < n i) (hw : ∀ i, 0 < w i) (hp : p ∈ Ioo (0:ℝ) 1)
local notation "D" => model hn hw hp

private theorem floor_score (c : ℝ) :
    score (D).Y (D).R (multiplier w c) = form n (w + multiplier w c) := by
  funext x
  change score (D).Y (D).R (multiplier (D).lam c) x = _
  rw [(D).geom.score_eq]
  change (∑ i, max (w i) c * block n i x) = _
  simp only [form, Pi.add_apply, weight_eq]

theorem floor_quantile (c : ℝ) :
    Quantile (law n) (form n (w + multiplier w c)) ((D).B c) ((D).t c) p := by
  rw [← floor_score hn hw hp c]
  exact ((D).cand c).quantile

theorem floor_attains (ho : (D).Optimal τ c) :
    (D).loss ((D).B c) =
      bound (law n) p ((D).B c) (form n (w + multiplier w c)) n (multiplier w c) τ := by
  rw [← floor_score hn hw hp c]
  exact ho.2.1

theorem floor_mean_zero (c : ℝ) : coordMean p ((D).B c) = 0 := by
  have h := (D).symmetric c
  funext j
  exact centered h.1 h.2.2 p j

/-- The endpoint choices also cover a constant spectrum. -/
theorem calibrated_floor (hτ : (D).mp ≤ τ) :
    ∃ c ∈ Icc (D).a (D).b, (D).Optimal τ c ∧
      (τ = (D).mp → c = (D).b) ∧
      (τ ∈ Ioo (D).mp ((D).M (D).a) → c ∈ Ioo (D).a (D).b ∧ (D).M c = τ) ∧
      ((D).M (D).a ≤ τ → multiplier w c = 0) := by
  have H := main_theorem hn hw hp
  have hab : (D).a ≤ (D).b := (D).lower (D).hi
  have hz : multiplier w (D).a = 0 := by
    funext i
    exact max_eq_right (sub_nonpos.mpr ((D).lower i))
  rcases hτ.eq_or_lt with e | e
  · subst τ
    refine ⟨(D).b, right_mem_Icc.mpr hab, H.ball.1, fun _ => rfl,
      fun hi => (lt_irrefl _ hi.1).elim, fun h => ?_⟩
    have he : (D).a = (D).b := hab.eq_or_lt.resolve_right fun lt =>
      (not_lt_of_ge h) (H.endpoints.1.symm.trans_lt
        (H.decreasing lt (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) lt))
    rw [← he, hz]
  rcases lt_or_ge τ ((D).M (D).a) with h | h
  · obtain ⟨c, hc, he, ho, _⟩ := H.interior τ ⟨e, h⟩
    exact ⟨c, Ioo_subset_Icc_self hc, ho, fun ht => (e.ne ht.symm).elim,
      fun _ => ⟨hc, he⟩, fun ht => (h.not_ge ht).elim⟩
  · exact ⟨(D).a, left_mem_Icc.mpr hab, H.inactive τ h, fun ht => (e.ne ht.symm).elim,
      fun hi => (hi.2.not_ge h).elim, fun _ => hz⟩

/-- Equation (7) and its rigidity for every measurable competitor. -/
theorem all_floor_compare (ho : (D).Optimal τ c) (ha : MeasurableSet A)
    (hm : (law n).real A = p) (hv : V p A ≤ τ) :
    (D).loss ((D).B c) + form n w (coordMean p A) ≤ (D).loss A ∧
    ((D).loss A = (D).loss ((D).B c) + form n w (coordMean p A) ↔ A =ᵐ[law n] (D).B c) := by
  have hq := floor_quantile hn hw hp c
  have hu := multiplier_nonneg w c
  rw [floor_attains hn hw hp ho, ← le_sub_iff_add_le, ← sub_eq_iff_eq_add]
  refine ⟨all_lower_bound hw hu hq ha hm hv, fun he =>
    all_eq_of_attain hw hu hq ha hm hv hn ((D).ht c) he, fun e => ?_⟩
  rw [← floor_attains hn hw hp ho]
  have hz : form n w (coordMean p A) = 0 := by
    apply (mean_penalty_eq_zero hw p A).mpr
    rw [← floor_mean_zero hn hw hp c]
    funext j
    unfold coordMean mean
    rw [setIntegral_congr_set e]
  rw [hz, sub_zero]
  change mean (law n) p A (form n w) = mean (law n) p ((D).B c) (form n w)
  unfold mean
  rw [setIntegral_congr_set e]

include hn hw hp in
theorem dual_quantile (hu : ∀ i, 0 ≤ u i) :
    ∃ t > 0, Quantile (law n) (form n (w + u)) {x | form n (w + u) x ≤ t} t p ∧
      ∀ B s, Quantile (law n) (form n (w + u)) B s p →
        t = s ∧ {x | form n (w + u) x ≤ t} = B := by
  have hpos : ∀ i, 0 < (w + u) i := fun i => add_pos_of_pos_of_nonneg (hw i) (hu i)
  obtain ⟨t, ht, h⟩ := form_quantile hn hpos hp
  exact ⟨t, ht, h, fun _ _ => form_quantile_unique hn hpos h⟩

theorem floor_saturation (ho : (D).Optimal τ c) (i : ι) (hi : 0 < multiplier w c i) :
    blockTrace p ((D).B c) i = (n i : ℝ) * τ := by
  have hs : SymmetricMass (law n) p ((D).B c) := ho.1.1
  have hv : V p ((D).B c) ≤ τ := ho.1.2
  have hf (j : ι) : mean (law n) p ((D).B c) (block n j) ≤ (n j : ℝ) * τ := by
    rw [covariance_trace hs]
    exact (blockTrace_le p ((D).B c) j).trans
      (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _))
  have he : slack (law n) p ((D).B c) (block n) n (multiplier w c) τ i = 0 :=
    complementary_of_attain (D).hy (D).hr ((D).cand c).quantile hs.1 hs.2.1
      (multiplier_nonneg w c) hf ho.2.1 i
  unfold slack at he
  rw [covariance_trace hs] at he
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hi.ne')).symm

/-- The image description keeps the quantile explicit. By dual_quantile each
nonnegative multiplier contributes exactly one value. -/
def dualValues (n : ι → ℕ) (w : ι → ℝ) (p τ : ℝ) : Set ℝ :=
  {v | ∃ u : ι → ℝ, (∀ i, 0 ≤ u i) ∧ ∃ B t,
    Quantile (law n) (form n (w + u)) B t p ∧
    v = bound (law n) p B (form n (w + u)) n u τ}

theorem floor_dual_max (ho : (D).Optimal τ c) :
    IsGreatest (dualValues n w p τ) ((D).loss ((D).B c)) := by
  refine ⟨⟨multiplier w c, multiplier_nonneg w c, _, _, floor_quantile hn hw hp c,
    floor_attains hn hw hp ho⟩, ?_⟩
  rintro _ ⟨u, hu, B, t, h, rfl⟩
  have hs : SymmetricMass (law n) p ((D).B c) := ho.1.1
  have he := all_lower_bound hw hu h hs.1 hs.2.1 (show V p ((D).B c) ≤ τ from ho.1.2)
  rw [(mean_penalty_eq_zero hw p _).mpr (floor_mean_zero hn hw hp c), sub_zero] at he
  exact he

theorem all_duality (hτ : (D).mp ≤ τ) :
    ∃ c ∈ Icc (D).a (D).b, (D).Optimal τ c ∧
      (D).loss ((D).B c) =
        bound (law n) p ((D).B c) (form n (w + multiplier w c)) n (multiplier w c) τ ∧
      IsGreatest (dualValues n w p τ) ((D).loss ((D).B c)) ∧
      ∀ A, MeasurableSet A → (law n).real A = p → V p A ≤ τ →
        (D).loss ((D).B c) + form n w (coordMean p A) ≤ (D).loss A ∧
        ((D).loss A = (D).loss ((D).B c) + form n w (coordMean p A) ↔
          A =ᵐ[law n] (D).B c) := by
  obtain ⟨c, hc, ho, _⟩ := calibrated_floor hn hw hp hτ
  exact ⟨c, hc, ho, floor_attains hn hw hp ho, floor_dual_max hn hw hp ho,
    fun _ => all_floor_compare hn hw hp ho⟩

end Rerandomization.Gaussian
