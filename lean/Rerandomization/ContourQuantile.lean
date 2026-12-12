module

public import Rerandomization.JointBlockIntegrals
public import Rerandomization.GaussianModel

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Rerandomization.Gaussian.Joint
open Calibration

variable {ι : Type} [Fintype ι] {n : ι → ℕ} {w : ι → ℝ} {z t p x y : ℝ}

def rayScore (n : ι → ℕ) (w : ι → ℝ) (z : ℝ) (u : BlockCoord n → ℝ) :=
  max (X n u) (form n w u / z)

theorem continuous_rayScore (n : ι → ℕ) (w : ι → ℝ) (z : ℝ) :
    Continuous (rayScore n w z) :=
  (continuous_X n).max ((continuous_Y n w).div_const z)

theorem ray_event (n : ι → ℕ) (w : ι → ℝ) (hz : 0 < z) (t : ℝ) :
    {u | rayScore n w z u ≤ t} = A n w t (z * t) := by
  ext u
  simp only [rayScore, A, mem_ofPred_eq, max_le_iff, div_le_iff₀ hz, mul_comm t z]

variable [Nonempty ι] (hn : ∀ i, 0 < n i) (hw : ∀ i, 0 < w i)
    (hp : p ∈ Ioo (0:ℝ) 1)

include hn hw in
theorem ray_null (hz : 0 < z) (t : ℝ) :
    ∀ᵐ u ∂law n, rayScore n w z u ≠ t := by
  filter_upwards [form_null hn (w := fun _ => 1) (fun _ => one_pos) t,
    form_null hn hw (t * z)] with u hx hy
  simp only [form, one_mul] at hx
  unfold rayScore X
  rcases max_choice (∑ i, block n i u) (form n w u / z) with h | h
  · rwa [h]
  · rw [h]
    exact fun e => hy ((div_eq_iff hz.ne').mp e)

include hn hw in
theorem ray_strict (_hz : 0 < z) :
    StrictMonoOn (cdf (law n) (rayScore n w z)) (Ioi 0) := by
  classical
  have : (law n).IsOpenPosMeasure := product_support
  apply strict_cdf (continuous_rayScore n w z)
  intro s hs
  obtain ⟨i⟩ := ‹Nonempty ι›
  let k := max 1 (w i / z)
  have hk : 0 < k := lt_max_of_lt_left one_pos
  have hr := div_pos hs hk
  obtain ⟨u, hu⟩ := (geometry hn hw).axis i _ hr
  refine ⟨u, ?_⟩
  simp only [rayScore, X, form, hu, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [mul_div_right_comm]
  simpa only [k, max_mul_of_nonneg _ _ hr.le, one_mul] using mul_div_cancel₀ s hk.ne'

include hn hw hp in
theorem ray_quantile (hz : 0 < z) : ∃ t > 0, F n w t (z * t) = p := by
  have hnz : ∀ᵐ u ∂law n, 0 ≤ rayScore n w z u :=
    .of_forall fun _ => le_max_of_le_left
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  obtain ⟨s, hs, he⟩ := quantile_exists (continuous_rayScore n w z).measurable hnz
    (ray_null hn hw hz) hp
  rw [cdf, ray_event n w hz] at he
  exact ⟨s, hs, he⟩

/-- Only positive ratios parameterize the contour. -/
def xAt (z : ℝ) := if hz : 0 < z then (ray_quantile hn hw hp hz).choose else 0

def yAt (z : ℝ) := z * xAt hn hw hp z

theorem xAt_pos (hz : 0 < z) : 0 < xAt hn hw hp z := by
  rw [xAt, dite_eq_left hz]
  exact (ray_quantile hn hw hp hz).choose_spec.1

theorem yAt_pos (hz : 0 < z) : 0 < yAt hn hw hp z :=
  mul_pos hz (xAt_pos hn hw hp hz)

theorem F_xAt (hz : 0 < z) :
    F n w (xAt hn hw hp z) (z * xAt hn hw hp z) = p := by
  rw [xAt, dite_eq_left hz]
  exact (ray_quantile hn hw hp hz).choose_spec.2

theorem xAt_unique (hz : 0 < z) (ht : 0 < t) (he : F n w t (z * t) = p) :
    t = xAt hn hw hp z := by
  apply (ray_strict hn hw hz).injOn ht (xAt_pos hn hw hp hz)
  simp only [cdf, ray_event n w hz]
  exact he.trans (F_xAt hn hw hp hz).symm

/-- The logarithmic parameter lets us use the global quantile continuity lemma. -/
theorem continuous_xAt_exp : Continuous fun u => xAt hn hw hp (Real.exp u) := by
  apply continuous_quantile (F := fun u => cdf (law n) (rayScore n w (Real.exp u)))
    (p := p) _ (fun u => ray_strict hn hw (Real.exp_pos u))
    (fun u => xAt_pos hn hw hp (Real.exp_pos u))
  · intro u
    rw [cdf, ray_event n w (Real.exp_pos u)]
    exact F_xAt hn hw hp (Real.exp_pos u)
  · intro s
    exact continuous_cdf (Q := fun u => rayScore n w (Real.exp u)) (t := fun _ => s)
      (fun _ => (continuous_rayScore _ _ _).measurable)
      (fun _ => continuous_const.max (continuous_const.div Real.continuous_exp
        (fun u => (Real.exp_pos u).ne')))
      (fun u => ray_null hn hw (Real.exp_pos u) s) continuous_const

theorem continuousOn_xAt : ContinuousOn (xAt hn hw hp) (Ioi 0) := by
  have h := (continuous_xAt_exp hn hw hp).comp_continuousOn
    (Real.continuousOn_log.mono (show Ioi (0:ℝ) ⊆ {0}ᶜ from fun _ h => (ne_of_gt h)))
  exact h.congr fun z hz => by simp [Real.exp_log (show 0 < z from hz)]

theorem continuousOn_yAt : ContinuousOn (yAt hn hw hp) (Ioi 0) :=
  continuousOn_id.mul (continuousOn_xAt hn hw hp)

local notation "D" => model hn hw hp

theorem form_bounds (u : BlockCoord n → ℝ) :
    (D).a * X n u ≤ form n w u ∧ form n w u ≤ (D).b * X n u := by
  have h (i) : 0 ≤ block n i u := Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [X, form, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ((D).lower i) (h i),
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ((D).upper i) (h i)⟩

theorem left_event (hz : 0 < z) (hle : z ≤ (D).a) :
    A n w ((D).t (D).a / z) ((D).t (D).a) = (D).B (D).a := by
  ext u
  rw [(D).euclidean_level]
  change (X n u ≤ (D).t (D).a / z ∧ form n w u ≤ (D).t (D).a) ↔ form n w u ≤ (D).t (D).a
  refine ⟨And.right, fun hu => ⟨(le_div_iff₀ hz).mpr ?_, hu⟩⟩
  have hx : 0 ≤ X n u := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right hle hx).trans ((form_bounds hn hw hp u).1.trans hu)

theorem right_event (hle : (D).b ≤ z) :
    A n w (D).q (z * (D).q) = (D).B (D).b := by
  ext u
  rw [(D).ball_quantile.level]
  change (X n u ≤ (D).q ∧ form n w u ≤ z * (D).q) ↔ X n u ≤ (D).q
  refine ⟨And.left, fun hu => ⟨hu, (form_bounds hn hw hp u).2.trans ?_⟩⟩
  exact mul_le_mul hle hu (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (((D).geom.pos (D).hi).le.trans hle)

theorem thresholds_left (hz : 0 < z) (hle : z ≤ (D).a) :
    xAt hn hw hp z = (D).t (D).a / z ∧ yAt hn hw hp z = (D).t (D).a := by
  have e : (D).t (D).a / z = xAt hn hw hp z := by
    apply xAt_unique hn hw hp hz (div_pos ((D).ht _) hz)
    rw [F, mul_div_cancel₀ _ hz.ne', left_event hn hw hp hz hle]
    exact ((D).cand (D).a).quantile.mass
  exact ⟨e.symm, by rw [yAt, ← e, mul_div_cancel₀ _ hz.ne']⟩

theorem thresholds_right (hz : 0 < z) (hle : (D).b ≤ z) :
    xAt hn hw hp z = (D).q ∧ yAt hn hw hp z = z * (D).q := by
  have hq : 0 < (D).q := div_pos ((D).ht _) ((D).geom.pos (D).hi)
  have e : (D).q = xAt hn hw hp z := by
    apply xAt_unique hn hw hp hz hq
    rw [F, right_event hn hw hp hle]
    exact (D).ball_quantile.mass
  exact ⟨e.symm, by rw [yAt, ← e]⟩

theorem A_left (hz : 0 < z) (hle : z ≤ (D).a) :
    A n w (xAt hn hw hp z) (yAt hn hw hp z) = (D).B (D).a := by
  obtain ⟨hx, hy⟩ := thresholds_left hn hw hp hz hle
  rw [hx, hy, left_event hn hw hp hz hle]

theorem A_right (hz : 0 < z) (hle : (D).b ≤ z) :
    A n w (xAt hn hw hp z) (yAt hn hw hp z) = (D).B (D).b := by
  obtain ⟨hx, hy⟩ := thresholds_right hn hw hp hz hle
  rw [hx, hy, right_event hn hw hp hle]

theorem endpoint_quantiles :
    Duality.Quantile (law n) (form n w) ((D).B (D).a) ((D).t (D).a) p ∧
    Duality.Quantile (law n) (X n) ((D).B (D).b) (D).q p := by
  have h := ((D).cand (D).a).quantile
  exact ⟨⟨hp.1, h.measurable, h.mass, (D).euclidean_level⟩, (D).ball_quantile⟩

def ratio (x y : ℝ) := y / x

theorem thresholds_of_mass (hx : 0 < x) (hy : 0 < y) (he : F n w x y = p) :
    xAt hn hw hp (ratio x y) = x ∧ yAt hn hw hp (ratio x y) = y := by
  have e : ratio x y * x = y := div_mul_cancel₀ _ hx.ne'
  have hz : 0 < ratio x y := div_pos hy hx
  have h := xAt_unique hn hw hp hz hx (by rwa [e])
  exact ⟨h.symm, by rw [yAt, ← h, e]⟩

def clipRatio (z : ℝ) := max (D).a (min z (D).b)

theorem clipRatio_mem (z : ℝ) : clipRatio hn hw hp z ∈ Icc (D).a (D).b :=
  ⟨le_max_left _ _, max_le ((D).lower (D).hi) (min_le_right _ _)⟩

theorem A_clip (hz : 0 < z) :
    let c := clipRatio hn hw hp z
    A n w (xAt hn hw hp z) (yAt hn hw hp z) =
      A n w (xAt hn hw hp c) (yAt hn hw hp c) := by
  have ha : 0 < (D).a := (D).geom.pos (D).lo
  have hab : (D).a ≤ (D).b := (D).lower (D).hi
  dsimp only [clipRatio]
  rcases le_total z (D).a with hl | hl
  · rw [max_eq_left ((min_le_left _ _).trans hl), A_left hn hw hp hz hl,
      A_left hn hw hp ha le_rfl]
  rcases le_total z (D).b with hu | hu
  · rw [min_eq_left hu, max_eq_right hl]
  · rw [min_eq_right hu, max_eq_right hab, A_right hn hw hp hz hu,
      A_right hn hw hp (ha.trans_le hab) le_rfl]

theorem representative (hx : 0 < x) (hy : 0 < y) (he : F n w x y = p) :
    ∃ z ∈ Icc (D).a (D).b, A n w x y = A n w (xAt hn hw hp z) (yAt hn hw hp z) := by
  obtain ⟨h₁, h₂⟩ := thresholds_of_mass hn hw hp hx hy he
  have hc := A_clip hn hw hp (z := ratio x y) (div_pos hy hx)
  rw [h₁, h₂] at hc
  exact ⟨_, clipRatio_mem hn hw hp (ratio x y), hc⟩

theorem singleton_interval [Subsingleton ι] : Icc (D).a (D).b = {(D).a} := by
  have he : (D).a = (D).b := congrArg (D).lam (Subsingleton.elim _ _)
  rw [← he, Icc_self]

end Rerandomization.Gaussian.Joint
