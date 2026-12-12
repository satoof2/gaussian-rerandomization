module

public import Rerandomization.GaussianModel

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Rerandomization.Gaussian
open Duality

variable {ι : Type} [Fintype ι] {n : ι → ℕ} {p : ℝ}
    {A : Set (BlockCoord n → ℝ)}

theorem integrable_shift_sq (a : BlockCoord n → ℝ) (j : BlockCoord n) :
    Integrable (fun x => ((x - a) j) ^ 2) (law n) := by
  simp only [Pi.sub_apply, sub_sq]
  exact ((coord_sq j).sub (((coord_integrable j).const_mul 2).mul_const (a j))).add
    (integrable_const _)

theorem integrable_shift_block (a : BlockCoord n → ℝ) (i : ι) :
    Integrable (fun x => block n i (x - a)) (law n) :=
  integrable_finsetSum _ fun j _ => integrable_shift_sq a ⟨i,j⟩

theorem integrable_shift_form (w : ι → ℝ) (a : BlockCoord n → ℝ) :
    Integrable (fun x => form n w (x - a)) (law n) :=
  integrable_finsetSum _ fun i _ => (integrable_shift_block a i).const_mul (w i)

theorem centered_sq_mean (hp : 0 < p) (hm : (law n).real A = p) (j : BlockCoord n) :
    mean (law n) p A (fun x => ((x - coordMean p A) j) ^ 2) = covariance p A j j := by
  let m := coordMean p A j
  have hi : Integrable (fun x => 2 * x j * m) ((law n).restrict A) :=
    (((coord_integrable j).const_mul 2).mul_const m).integrableOn
  change mean (law n) p A (fun x => (x j - m) ^ 2) = _
  unfold covariance mean
  simp only [sub_sq]
  have hs : Integrable (fun x => x j ^ 2) ((law n).restrict A) := (coord_sq j).integrableOn
  have hd : Integrable (fun x => x j ^ 2 - 2 * x j * m) ((law n).restrict A) := hs.sub hi
  rw [integral_add hd (integrable_const _),
    integral_sub hs hi, integral_mul_const, integral_const_mul,
    setIntegral_const, hm, smul_eq_mul]
  simp only [m, coordMean, mean, pow_two]
  field_simp
  ring

def blockTrace (p : ℝ) (A : Set (BlockCoord n → ℝ)) (i : ι) :=
  ∑ j : Fin (n i), covariance p A ⟨i,j⟩ ⟨i,j⟩

theorem blockTrace_eq (p : ℝ) (A : Set (BlockCoord n → ℝ)) (i : ι) :
    blockTrace p A i = mean (law n) p A (block n i) - block n i (coordMean p A) := by
  unfold blockTrace covariance block
  rw [Finset.sum_sub_distrib]
  simp only [mean, pow_two]
  rw [integral_finsetSum _ (fun j _ =>
    (coord_product_integrable (⟨i,j⟩ : BlockCoord n) ⟨i,j⟩).integrableOn), Finset.sum_div]

theorem centered_block_mean (hp : 0 < p) (hm : (law n).real A = p) (i : ι) :
    mean (law n) p A (fun x => block n i (x - coordMean p A)) = blockTrace p A i := by
  unfold blockTrace mean block
  rw [integral_finsetSum _ (fun j _ =>
    (integrable_shift_sq (coordMean p A) ⟨i,j⟩).integrableOn), Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => centered_sq_mean hp hm ⟨i,j⟩

theorem mean_shift_form (p : ℝ) (A : Set (BlockCoord n → ℝ)) (w : ι → ℝ)
    (a : BlockCoord n → ℝ) :
    mean (law n) p A (fun x => form n w (x - a)) =
      ∑ i, w i * mean (law n) p A (fun x => block n i (x - a)) := by
  unfold mean form
  rw [integral_finsetSum _ (fun i _ => ((integrable_shift_block a i).const_mul (w i)).integrableOn),
    Finset.sum_div]
  simp only [integral_const_mul, mul_div_assoc]

theorem centered_form_mean (hp : 0 < p) (hm : (law n).real A = p) (w : ι → ℝ) :
    mean (law n) p A (fun x => form n w (x - coordMean p A)) =
      ∑ i, w i * blockTrace p A i := by
  simp_rw [mean_shift_form, centered_block_mean hp hm]

theorem weighted_blockTrace (p : ℝ) (A : Set (BlockCoord n → ℝ)) (w : ι → ℝ) :
    ∑ i, w i * blockTrace p A i =
      mean (law n) p A (form n w) - form n w (coordMean p A) := by
  have h := mean_shift_form p A w 0
  simp only [sub_zero] at h
  rw [h]
  simp only [blockTrace_eq, mul_sub, Finset.sum_sub_distrib, form]

theorem blockTrace_le (p : ℝ) (A : Set (BlockCoord n → ℝ)) (i : ι) :
    blockTrace p A i ≤ (n i : ℝ) * V p A := by
  calc
    _ ≤ ∑ _ : Fin (n i), V p A := Finset.sum_le_sum fun j _ => cap.diag ⟨i,j⟩
    _ = _ := by simp [nsmul_eq_mul]

theorem sum_blockTrace_le (p : ℝ) (A : Set (BlockCoord n → ℝ)) :
    ∑ i, blockTrace p A i ≤ ((∑ i, n i : ℕ) : ℝ) * V p A := by
  rw [Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => blockTrace_le p A i

theorem trace_slack_nonneg {τ : ℝ} {u : ι → ℝ} (hv : V p A ≤ τ) (hu : ∀ i, 0 ≤ u i) :
    0 ≤ ∑ i, u i * ((n i : ℝ) * τ - blockTrace p A i) :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hu i) (sub_nonneg.mpr
    ((blockTrace_le p A i).trans (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _))))

variable {w : ι → ℝ}

theorem mean_penalty_nonneg (hw : ∀ i, 0 < w i) (p : ℝ) (A : Set (BlockCoord n → ℝ)) :
    0 ≤ form n w (coordMean p A) := by
  rw [form_eq]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hw j.1).le (sq_nonneg _)

theorem mean_penalty_eq_zero (hw : ∀ i, 0 < w i) (p : ℝ) (A : Set (BlockCoord n → ℝ)) :
    form n w (coordMean p A) = 0 ↔ coordMean p A = 0 := by
  rw [form_eq]
  unfold Ellipsoid.Q
  constructor
  · intro h
    funext j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => mul_nonneg (hw k.1).le (sq_nonneg (coordMean p A k)))).mp h j
        (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hj).resolve_left (hw j.1).ne')
  · intro h
    simp [h]

end Rerandomization.Gaussian
