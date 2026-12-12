module

public import Rerandomization.Gaussian
public import Rerandomization.Main

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace Rerandomization.Gaussian
open Duality Ellipsoid

variable {ι : Type} [Fintype ι] {n : ι → ℕ} {p : ℝ}
    {A : Set (BlockCoord n → ℝ)}

theorem coord_integrable (a : ι) :
    Integrable (fun x : ι → ℝ => x a) (iid standard ι) := by
  refine ((coord_sq a).add (integrable_const (1 : ℝ))).mono'
    (measurable_pi_apply a).aestronglyMeasurable ?_
  filter_upwards with x
  simp only [Real.norm_eq_abs, Pi.add_apply]
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x a + 1)], by nlinarith [sq_nonneg (x a - 1)]⟩

theorem coord_product_integrable (a b : ι) :
    Integrable (fun x : ι → ℝ => x a * x b) (iid standard ι) := by
  refine ((coord_sq a).add (coord_sq b)).mono'
    ((measurable_pi_apply a).mul (measurable_pi_apply b)).aestronglyMeasurable ?_
  filter_upwards with x
  simp only [Real.norm_eq_abs, Pi.add_apply]
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x a + x b), sq_nonneg (x a), sq_nonneg (x b)],
    by nlinarith [sq_nonneg (x a - x b), sq_nonneg (x a), sq_nonneg (x b)]⟩

def coordMean (p : ℝ) (A : Set (BlockCoord n → ℝ)) (a : BlockCoord n) :=
  mean (law n) p A (fun x => x a)

def covariance (p : ℝ) (A : Set (BlockCoord n → ℝ)) (a b : BlockCoord n) :=
  mean (law n) p A (fun x => x a * x b) - coordMean p A a * coordMean p A b

theorem covariance_trace (h : SymmetricMass (law n) p A) (i : ι) :
    mean (law n) p A (block n i) =
      ∑ j : Fin (n i), covariance p A ⟨i,j⟩ ⟨i,j⟩ := by
  refine block_trace (n := n) (R := block n) (K := covariance p A)
    (X := fun a x => x a) coord_sq (centered h.1 h.2.2 p) ?_ (fun _ _ => rfl) i
  intro a
  simp only [covariance, coordMean, pow_two]


variable (K : BlockCoord n → BlockCoord n → ℝ)

def directions : Set ℝ :=
  {r | ∃ z : BlockCoord n → ℝ, (∑ a, z a ^ 2) = 1 ∧
    (∑ a, z a * ∑ b, K a b * z b) = r}

def V (p : ℝ) (A : Set (BlockCoord n → ℝ)) := sSup (directions (covariance p A))

theorem bounded : BddAbove (directions K) := by
  refine ⟨∑ a, ∑ b, |K a b|, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have h (a) : |z a| ≤ 1 := by
    have ha : z a ^ 2 ≤ 1 := hz ▸ Finset.single_le_sum
      (f := fun b => z b ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul]
  exact (mul_le_of_le_one_left (by positivity) (h a)).trans
    (mul_le_of_le_one_right (abs_nonneg _) (h b))

theorem cap : CovarianceCap (covariance p A) (V p A) := by
  intro z
  let s := ∑ a, z a ^ 2
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hs.eq_or_lt with he | hp
  · have hz : z = 0 := by
      ext a
      have ha : z a ^ 2 ≤ s := Finset.single_le_sum
        (f := fun b => z b ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
      simp only [Pi.zero_apply]
      nlinarith
    simp [hz]
  let r := Real.sqrt s
  have hr : r ^ 2 = s := Real.sq_sqrt hs
  rw [← div_le_iff₀ hp]
  apply le_csSup (bounded _)
  refine ⟨fun a => z a / r, ?_, ?_⟩
  · simp_rw [div_pow, ← Finset.sum_div, hr]
    exact div_self hp.ne'
  · rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a _
    simp_rw [← mul_div_assoc, ← Finset.sum_div]
    rw [div_mul_div_comm, ← pow_two, hr]


theorem ellipsoid_covariance (hn : ∀ i, 0 < n i) (hp : 0 < p) (w : ι → ℝ) (t : ℝ)
    (a b : BlockCoord n) :
    covariance p {x | form n w x ≤ t} a b =
      if a = b then varianceRatio n p (truncated n w t) a.1 else 0 := by
  let W := fun j : BlockCoord n => w j.1
  let B := {x | Q W x ≤ t}
  have hm : MeasurableSet B := measurableSet_le (continuous_Q W).measurable measurable_const
  have hs (x) : x ∈ B ↔ -x ∈ B := by simp [B, Q]
  rw [form_eq]
  unfold covariance coordMean mean
  have hz := centered hm hs p a
  unfold mean at hz
  rw [hz, zero_mul, sub_zero, ← integral_indicator hm]
  split
  · subst b
    apply (div_eq_iff hp.ne').mpr
    apply mul_left_cancel₀ (show (n a.1 : ℝ) ≠ 0 by exact_mod_cast (hn a.1).ne')
    rw [← mul_assoc, mul_right_comm, mul_varianceRatio _ hn hp, truncated_eq w t a]
    congr 1
    unfold Ellipsoid.moment
    apply integral_congr_ae
    filter_upwards with x
    simp [B, W, indicator, Ellipsoid.sq, pow_two]
  · rename_i hab
    let s := fun j => if j = a then (-1 : ℝ) else 1
    have hsign : ∀ j, s j = 1 ∨ s j = -1 := by intro j; simp [s]; tauto
    have hsq : ∀ j, s j ^ 2 = 1 := by intro j; simp [s, ite_pow]
    let f := B.indicator (fun x => x a * x b)
    have hf : Measurable f := ((measurable_pi_apply a).mul (measurable_pi_apply b)).indicator hm
    have he (x : BlockCoord n → ℝ) : f (fun j => s j * x j) = -f x := by
      simp only [f, B, indicator, mem_ofPred_eq, sign_eq W x s hsq]
      split <;> simp [s, Ne.symm hab]
    have mp := signs s hsign
    suffices (∫ x, f x ∂law n) = 0 by rw [this, zero_div]
    apply eq_zero_of_neg_eq
    calc
      _ = ∫ x, f (fun j => s j * x j) ∂law n := by simp_rw [he, integral_neg]
      _ = _ := by rw [← integral_map mp.measurable.aemeasurable hf.aestronglyMeasurable, mp.map_eq]

variable [Nonempty ι]

theorem variance (hn : ∀ i, 0 < n i) (hp : 0 < p) (w : ι → ℝ) (t : ℝ) :
    V p {x | form n w x ≤ t} = maxVarianceRatio (varianceRatio n p (truncated n w t)) := by
  let v := varianceRatio n p (truncated n w t)
  obtain ⟨i, hi, _⟩ := weightedRatio_attained v (show (0 : ℝ) < 1 by norm_num)
  let a : BlockCoord n := ⟨i, 0, hn i⟩
  let B := {x | form n w x ≤ t}
  have hd : covariance p B a a = maxVarianceRatio v := by
    rw [ellipsoid_covariance hn hp, ite_eq_left rfl]
    exact hi
  apply le_antisymm
  · apply csSup_le
    · exact ⟨covariance p B a a, fun b => if b = a then 1 else 0,
        by simp [ite_pow], by simp [B, ite_mul, mul_ite]⟩
    rintro _ ⟨z, hz, rfl⟩
    calc
      _ ≤ ∑ b, maxVarianceRatio v * z b ^ 2 := by
        refine Finset.sum_le_sum fun b _ => ?_
        simp only [ellipsoid_covariance hn hp, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
        rw [mul_left_comm, ← pow_two]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        simpa [ite_mul] using weightedRatio_le_max v (fun k => if k = b.1 then 1 else 0)
          (by intro k; split <;> norm_num) (by simp)
      _ = _ := by rw [← Finset.mul_sum, hz, mul_one]
  · exact hd.ge.trans (cap.diag a)


variable {w : ι → ℝ} (hn : ∀ i, 0 < n i) (hw : ∀ i, 0 < w i) (hp : p ∈ Ioo (0:ℝ) 1)

/-- Choose extremal blocks and one positive quantile at each floor. -/
def model (hn : ∀ i, 0 < n i) (hw : ∀ i, 0 < w i) (hp : p ∈ Ioo (0:ℝ) 1) :
    FloorModel ι (law n) :=
  let l := Finset.univ.exists_min_image w Finset.univ_nonempty
  let u := Finset.univ.exists_max_image w Finset.univ_nonempty
  let W := fun (c : ℝ) i => max (w i) c
  let t := fun c => (candidate hn hw hp c).choose
  { n := n
    hn := hn
    lam := w
    lo := l.choose
    hi := u.choose
    lower := fun i => l.choose_spec.2 i (Finset.mem_univ i)
    upper := fun i => u.choose_spec.2 i (Finset.mem_univ i)
    p := p
    small := hp.2
    R := block n
    Y := form n w
    geom := geometry hn hw
    even := even
    hr := integrable_block
    B := fun c => {x | form n (W c) x ≤ t c}
    t := t
    v := fun c => varianceRatio n p (truncated n (W c) (t c))
    ht := fun c => (candidate hn hw hp c).choose_spec.1
    cand := fun c => (candidate hn hw hp c).choose_spec.2
    null := by
      intro c s
      rw [funext ((geometry hn hw).score_eq c)]
      exact form_null hn (w := W c) (fun i => (hw i).trans_le (le_max_left _ _)) s
    V := V p
    variance := fun c => variance hn hp.1 (W c) (t c)
    K := covariance p
    cap := fun _ _ => cap
    trace := fun _ h => covariance_trace h }

theorem model_X (x : BlockCoord n → ℝ) :
    (model hn hw hp).X x = ∑ i, block n i x := rfl

theorem model_dim : (model hn hw hp).dim = ∑ i, n i := rfl

end Rerandomization.Gaussian
