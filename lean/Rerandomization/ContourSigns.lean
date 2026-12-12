module

public import Rerandomization.JointRegularity
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace Rerandomization.Gaussian.Joint
open MomentBoundary

variable {ι : Type} [Fintype ι] {n : ι → ℕ} {w : ι → ℝ} {i : ι} {x y z : ℝ}

private theorem q_strict {m : ℕ} (hm : 0 < m) (ht : 0 < x) : 0 < q m x :=
  mul_pos ht (gammaPDFReal_pos (by positivity) (by norm_num) ht)

private theorem active_nn {m : ℕ} (hm : 0 < m) (u v : ℝ) : 0 ≤ active m u v := by
  unfold active
  split
  · rename_i h
    exact (q_strict hm h.1).le
  · exact le_rfl

private theorem active_integral_pos {m : ℕ} (hm : 0 < m)
    {u v : (BlockCoord n → ℝ) → ℝ} (hu : Continuous u) (hv : Continuous v)
    (h₀ : 0 < u 0) (h₁ : u 0 < v 0) :
    0 < ∫ r, active m (u r) (v r) ∂law n := by
  rw [integral_pos_iff_support_of_nonneg (fun _ => active_nn hm _ _)
    (integrable_active hm hu.measurable hv.measurable)]
  have hopen : IsOpen {r | 0 < u r ∧ u r < v r} :=
    (isOpen_lt continuous_const hu).inter (isOpen_lt hu hv)
  apply lt_of_lt_of_le (open_pos hopen ⟨0, h₀, h₁⟩)
  apply measure_mono
  intro r hr
  change active m (u r) (v r) ≠ 0
  change 0 < u r ∧ u r < v r at hr
  rw [active, ite_eq_left hr]
  exact (q_strict hm hr.1).ne'

variable [Nontrivial ι] (hn : ∀ i, 0 < n i) (hw : ∀ i, 0 < w i)
    (hinj : Function.Injective w)

include hn hw hinj

theorem T_nonneg (i : ι) (x y : ℝ) : 0 ≤ T n w i x y := by
  classical
  rw [(partials hn hw hinj i x y).T_eq]
  exact integral_nonneg fun _ => active_nn (hn i) _ _

theorem S_nonneg (i : ι) (x y : ℝ) : 0 ≤ S n w i x y := by
  classical
  rw [(partials hn hw hinj i x y).S_eq]
  exact div_nonneg (integral_nonneg fun _ => active_nn (hn i) _ _) (hw i).le

theorem T_pos (hx : 0 < x) (hi : w i < z) : 0 < T n w i x (z*x) := by
  classical
  rw [(partials hn hw hinj i x (z*x)).T_eq]
  apply active_integral_pos (hn i) (continuous_a _ _ _) (continuous_b _ _ _ _)
  · simpa [a, Xminus, block] using hx
  · simp [a, b, Xminus, Yminus, block]
    rw [lt_div_iff₀ (hw i), mul_comm x]
    exact mul_lt_mul_of_pos_right hi hx

theorem S_pos (hx : 0 < x) (hz : 0 < z) (hi : z < w i) : 0 < S n w i x (z*x) := by
  classical
  rw [(partials hn hw hinj i x (z*x)).S_eq]
  refine div_pos (active_integral_pos (hn i) (continuous_b _ _ _ _) (continuous_a _ _ _) ?_ ?_)
    (hw i)
  · simpa [b, Yminus, block] using div_pos (mul_pos hz hx) (hw i)
  · simp [a, b, Xminus, Yminus, block]
    rw [div_lt_iff₀ (hw i), mul_comm x]
    exact mul_lt_mul_of_pos_right hi hx

theorem fx_nonneg (hx : 0 < x) (hy : 0 < y) :
    0 ≤ deriv (fun t => F n w t y) x := by
  classical
  rw [((quadrant_partials hn hw hinj).fx (x,y) ⟨hx, hy⟩).deriv]
  exact div_nonneg (Finset.sum_nonneg fun j _ => T_nonneg hn hw hinj j _ _) hx.le

theorem fy_nonneg (hx : 0 < x) (hy : 0 < y) :
    0 ≤ deriv (F n w x) y := by
  classical
  rw [((quadrant_partials hn hw hinj).fy (x,y) ⟨hx, hy⟩).deriv]
  exact div_nonneg (Finset.sum_nonneg fun j _ =>
    mul_nonneg (hw j).le (S_nonneg hn hw hinj j _ _)) hy.le

theorem fx_pos (hx : 0 < x) (hi : w i < z) :
    0 < deriv (fun t => F n w t (z*x)) x := by
  classical
  have hy := mul_pos ((hw i).trans hi) hx
  rw [((quadrant_partials hn hw hinj).fx (x,z*x) ⟨hx, hy⟩).deriv]
  exact div_pos (Finset.sum_pos' (fun j _ => T_nonneg hn hw hinj j _ _)
    ⟨i, Finset.mem_univ _, T_pos hn hw hinj hx hi⟩) hx

theorem fy_pos (hx : 0 < x) (hz : 0 < z) (hi : z < w i) :
    0 < deriv (F n w x) (z*x) := by
  classical
  have hy := mul_pos hz hx
  rw [((quadrant_partials hn hw hinj).fy (x,z*x) ⟨hx, hy⟩).deriv]
  exact div_pos (Finset.sum_pos' (fun j _ => mul_nonneg (hw j).le (S_nonneg hn hw hinj j _ _))
    ⟨i, Finset.mem_univ _, mul_pos (hw i) (S_pos hn hw hinj hx hz hi)⟩) hy

/-- At every positive slope some weight differs from z, including at a knot. -/
theorem radial_pos (hx : 0 < x) (hz : 0 < z) :
    0 < deriv (fun t => F n w t (z*x)) x + z * deriv (F n w x) (z*x) := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ z := by
    by_contra! h
    obtain ⟨i, j, hij⟩ := exists_pair_ne ι
    exact hij (hinj ((h i).trans (h j).symm))
  rcases hi.lt_or_gt with h | h
  · exact add_pos_of_pos_of_nonneg (fx_pos hn hw hinj hx h)
      (mul_nonneg hz.le (fy_nonneg hn hw hinj hx (mul_pos hz hx)))
  · exact add_pos_of_nonneg_of_pos (fx_nonneg hn hw hinj hx (mul_pos hz hx))
      (mul_pos hz (fy_pos hn hw hinj hx hz h))

/- On the shell swept out by the first threshold, y - Y dominates
(y - u) times the indicator of Y ≤ u, for every lower cutoff u. -/
omit [Nontrivial ι] hn hw hinj in
private theorem slack_mono (n : ι → ℕ) (w : ι → ℝ) {u y : ℝ} (hu : u ≤ y) :
    Monotone fun t => y * F n w t y - (∑ j, w j * G n w j t y) - (y-u) * F n w t u := by
  let g (r : BlockCoord n → ℝ) := y - form n w r
  let f (t : ℝ) (r : BlockCoord n → ℝ) :=
    (A n w t y).indicator g r - (A n w t u).indicator (fun _ => y-u) r
  have ig : Integrable g (law n) := (integrable_const y).sub (integrable_form w)
  have hf (t) : Integrable (f t) (law n) :=
    (ig.indicator (measurable_A _ _ _ _)).sub
      ((integrable_const _).indicator (measurable_A _ _ _ _))
  have eq (t) : y * F n w t y - (∑ j, w j * G n w j t y) - (y-u) * F n w t u =
      ∫ r, f t r ∂law n := by
    have hi (j : ι) : Integrable (fun r => w j * block n j r)
        ((law n).restrict (A n w t y)) := (integrable_block j).integrableOn.const_mul _
    unfold f
    rw [integral_sub (ig.indicator (measurable_A _ _ _ _))
      ((integrable_const _).indicator (measurable_A _ _ _ _)),
      integral_indicator (measurable_A _ _ _ _), integral_indicator (measurable_A _ _ _ _)]
    unfold g
    rw [integral_sub (integrable_const _) (integrable_form w).integrableOn,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
    unfold form G F
    rw [integral_finsetSum _ fun j _ => hi j]
    simp_rw [integral_const_mul]
    ring
  intro s t hst
  dsimp only
  rw [eq, eq]
  apply integral_mono (hf s) (hf t)
  intro r
  by_cases hs : X n r ≤ s
  · simp [f, A, Set.indicator, hs, hs.trans hst]
  by_cases ht : X n r ≤ t
  · by_cases h : form n w r ≤ u
    · simp [f, A, Set.indicator, hs, ht, h, h.trans hu, g, sub_nonneg]
    by_cases hy : form n w r ≤ y
    · simp [f, A, Set.indicator, hs, ht, h, hy, g, sub_nonneg]
    · simp [f, A, Set.indicator, hs, ht, h, hy]
  · simp [f, A, Set.indicator, hs, ht]

theorem deficit_pos (hx : 0 < x) (hi : w i < z) :
    0 < z*x * deriv (fun t => F n w t (z*x)) x - ∑ j, w j * T n w j x (z*x) := by
  classical
  obtain ⟨r, hr, hrz⟩ := exists_between hi
  have hy := mul_pos ((hw i).trans hi) hx
  have hu := mul_pos ((hw i).trans hr) hx
  have hlt := mul_lt_mul_of_pos_right hrz hx
  have reg := quadrant_partials hn hw hinj
  have df (v : ℝ) (hv : 0 < v) : HasDerivAt (fun t => F n w t v)
      (deriv (fun t => F n w t v) x) x :=
    (reg.fx (x,v) ⟨hx,hv⟩).differentiableAt.hasDerivAt
  have dg := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    ((reg.moments (x,z*x) ⟨hx,hy⟩ j).gx.const_mul (w j))
  have h := (((df _ hy).const_mul (z*x)).sub dg).sub ((df _ hu).const_mul (z*x-r*x))
  exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hlt) (fx_pos hn hw hinj hx hr))
    (sub_nonneg.mp (h.nonneg_of_monotone (slack_mono n w hlt.le)))

end Rerandomization.Gaussian.Joint
