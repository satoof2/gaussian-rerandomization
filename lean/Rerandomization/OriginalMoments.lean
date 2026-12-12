module

public import Rerandomization.CovarianceEigen
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Rerandomization.GaussianMap
public import Rerandomization.SpectralMap
public import Rerandomization.CenteredTrace

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Matrix Set
open scoped RealInnerProductSpace Classical
namespace Rerandomization.Gaussian
open Duality

variable {d : ℕ}

namespace Original
variable (S : Matrix (Fin d) (Fin d) ℝ) (p : ℝ) (C : Set (EuclideanSpace ℝ (Fin d)))

def mu : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i => mean (multivariateGaussian 0 S) p C (fun y => y i)

def K : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j =>
  mean (multivariateGaussian 0 S) p C fun y => (y - mu S p C) i * (y - mu S p C) j

def loss := mean (multivariateGaussian 0 S) p C fun y => ‖y‖ ^ 2

def ratio (u : EuclideanSpace ℝ (Fin d)) :=
  mean (multivariateGaussian 0 S) p C (fun y => ⟪y - mu S p C, u⟫ ^ 2) /
    (u.ofLp ⬝ᵥ (S *ᵥ u.ofLp))

def ratios : Set ℝ := {r | ∃ u : EuclideanSpace ℝ (Fin d), u ≠ 0 ∧ ratio S p C u = r}

def worst := sSup (ratios S p C)

theorem trace_eq :
    (K S p C).trace = mean (multivariateGaussian 0 S) p C (fun y => ‖y - mu S p C‖ ^ 2) := by
  let ν := multivariateGaussian 0 S
  have hi : MemLp (fun y : EuclideanSpace ℝ (Fin d) => y - mu S p C) 2 ν :=
    (IsGaussian.memLp_two_id (μ := ν)).sub (memLp_const _)
  have hj (i : Fin d) : Integrable (fun y : EuclideanSpace ℝ (Fin d) => ((y - mu S p C) i) ^ 2) ν := by
    refine hi.norm.integrable_sq.mono' (by fun_prop) ?_
    filter_upwards with y
    simp only [Real.norm_eq_abs, abs_pow]
    simpa using pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (y - mu S p C) i) 2
  simp only [Matrix.trace, diag_apply, K, of_apply, mean, EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ (fun i _ => (hj i).integrableOn), Finset.sum_div]
  simp only [pow_two, ν]

end Original

variable {S : Matrix (Fin d) (Fin d) ℝ}

namespace SpectralMap
variable (B : SpectralMap S) (hS : S.PosDef) (p : ℝ) (C : Set (EuclideanSpace ℝ (Fin d)))

def event := B.T ⁻¹' C

theorem projected_T (u : EuclideanSpace ℝ (Fin d)) (x : BlockCoord B.n → ℝ) :
    ⟪B.T x, u⟫ = ∑ j, B.direction u j * x j := by
  simp_rw [inner_map_eq_sum, B.direction_apply]

include hS

theorem mu_eq :
    Original.mu S p C = B.T (coordMean p (B.event C)) := by
  ext i
  change mean (multivariateGaussian 0 S) p C (fun y => y i) = _
  rw [mean_preimage B.T hS B.direction_sq]
  have he (x : BlockCoord B.n → ℝ) :
      B.T x i = ∑ j, B.direction (EuclideanSpace.single i 1) j * x j := by
    simpa [EuclideanSpace.inner_single_right] using B.projected_T (EuclideanSpace.single i 1) x
  simp only [he, coordMean, mean, event]
  rw [integral_finsetSum _ (fun j _ =>
    ((coord_integrable j).const_mul (B.direction (EuclideanSpace.single i 1) j)).integrableOn),
    Finset.sum_div]
  simp only [integral_const_mul, mul_div_assoc]

theorem loss_eq :
    Original.loss S p C = mean (law B.n) p (B.event C) (form B.n B.w) := by
  unfold Original.loss
  rw [mean_preimage B.T hS B.direction_sq]
  simp only [B.norm_T_sq, event]

theorem penalty_eq :
    ‖Original.mu S p C‖ ^ 2 = form B.n B.w (coordMean p (B.event C)) := by
  rw [B.mu_eq hS, B.norm_T_sq]

variable {p C}
theorem trace_eq (hp : 0 < p) (hm : (multivariateGaussian 0 S).real C = p) :
    (Original.K S p C).trace = mean (law B.n) p (B.event C) (form B.n B.w) -
      form B.n B.w (coordMean p (B.event C)) := by
  have ha : (law B.n).real (B.event C) = p := (mass_preimage B.T hS B.direction_sq C).trans hm
  rw [Original.trace_eq, mean_preimage B.T hS B.direction_sq, B.mu_eq hS]
  simp only [← map_sub, B.norm_T_sq]
  exact (centered_form_mean hp ha B.w).trans (weighted_blockTrace _ _ _)

variable (p C) (F : Set (EuclideanSpace ℝ (Fin d)))

theorem loss_le_iff :
    Original.loss S p C ≤ Original.loss S p F ↔
      mean (law B.n) p (B.event C) (form B.n B.w) ≤
        mean (law B.n) p (B.event F) (form B.n B.w) := by
  rw [B.loss_eq hS, B.loss_eq hS]

variable {p C F}
theorem trace_le_iff (hp : 0 < p) (hc : (multivariateGaussian 0 S).real C = p)
    (hf : (multivariateGaussian 0 S).real F = p) :
    (Original.K S p C).trace ≤ (Original.K S p F).trace ↔
      mean (law B.n) p (B.event C) (form B.n B.w) - form B.n B.w (coordMean p (B.event C)) ≤
      mean (law B.n) p (B.event F) (form B.n B.w) - form B.n B.w (coordMean p (B.event F)) := by
  rw [B.trace_eq hS hp hc, B.trace_eq hS hp hf]

end SpectralMap

section
variable {ι : Type} [Fintype ι] {n : ι → ℕ} {p : ℝ} {A : Set (BlockCoord n → ℝ)}

theorem integrable_shift_product (a : BlockCoord n → ℝ) (i j : BlockCoord n) :
    Integrable (fun x => (x - a) i * (x - a) j) (law n) := by
  simp only [Pi.sub_apply, sub_mul]
  simp only [mul_sub]
  exact ((coord_product_integrable i j).sub ((coord_integrable i).mul_const (a j))).sub
    (((coord_integrable j).const_mul (a i)).sub (integrable_const _))

theorem centered_product (hp : 0 < p) (hm : (law n).real A = p) (i j : BlockCoord n) :
    mean (law n) p A (fun x => (x - coordMean p A) i * (x - coordMean p A) j) =
      covariance p A i j := by
  let a := coordMean p A
  have h₁ : Integrable (fun x => x i * x j) ((law n).restrict A) :=
    (coord_product_integrable i j).integrableOn
  have h₂ : Integrable (fun x => x i * a j) ((law n).restrict A) :=
    ((coord_integrable i).mul_const (a j)).integrableOn
  have h₃ : Integrable (fun x => a i * x j) ((law n).restrict A) :=
    ((coord_integrable j).const_mul (a i)).integrableOn
  have hl : Integrable (fun x => x i * x j - x i * a j) ((law n).restrict A) := h₁.sub h₂
  have hr : Integrable (fun x => a i * x j - a i * a j) ((law n).restrict A) :=
    h₃.sub (integrable_const _)
  change mean (law n) p A (fun x => (x i - a i) * (x j - a j)) = _
  unfold mean covariance
  simp only [sub_mul]
  simp only [mul_sub]
  rw [integral_sub hl hr, integral_sub h₁ h₂, integral_sub h₃ (integrable_const _),
    integral_mul_const, integral_const_mul, setIntegral_const, hm, smul_eq_mul]
  simp only [a, coordMean, mean]
  field_simp
  ring

theorem projected_variance (hp : 0 < p) (hm : (law n).real A = p) (z : BlockCoord n → ℝ) :
    mean (law n) p A (fun x => (∑ i, z i * (x - coordMean p A) i) ^ 2) =
      ∑ i, z i * ∑ j, covariance p A i j * z j := by
  let f := fun i j (x : BlockCoord n → ℝ) =>
    z i * ((x - coordMean p A) i * (x - coordMean p A) j) * z j
  have hi (i j) (_ : j ∈ Finset.univ) : Integrable (f i j) ((law n).restrict A) :=
    (((integrable_shift_product (coordMean p A) i j).const_mul (z i)).mul_const (z j)).integrableOn
  have he (x : BlockCoord n → ℝ) :
      (∑ i, z i * (x - coordMean p A) i) ^ 2 = ∑ i, ∑ j, f i j x := by
    rw [pow_two, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by unfold f; ring
  simp_rw [he, ← centered_product hp hm]
  unfold mean
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (hi i)), Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (hi i), Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold f
  rw [integral_mul_const, integral_const_mul]
  ring

end


theorem denominator_pos (hS : S.PosDef) {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) :
    0 < u.ofLp ⬝ᵥ (S *ᵥ u.ofLp) := by
  have hx : u.ofLp ≠ 0 := by
    intro he
    apply hu
    ext i
    exact congrFun he i
  simpa only [star_trivial] using hS.dotProduct_mulVec_pos hx

namespace SpectralMap

variable (B : SpectralMap S) (hS : S.PosDef) {p : ℝ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hp : 0 < p) (hm : (multivariateGaussian 0 S).real C = p)

theorem direction_norm (u : EuclideanSpace ℝ (Fin d)) :
    ∑ j, B.direction u j ^ 2 = u.ofLp ⬝ᵥ (S *ᵥ u.ofLp) := by
  simp_rw [B.direction_apply, B.direction_sq]

theorem coord_nonempty : Nonempty (BlockCoord B.n) :=
  ⟨⟨⟨0, B.hk⟩, ⟨0, B.hn _⟩⟩⟩

include hS hp hm

theorem ratio_eq (u : EuclideanSpace ℝ (Fin d)) :
    Original.ratio S p C u =
      (∑ i, B.direction u i * ∑ j, covariance p (B.event C) i j * B.direction u j) /
        (u.ofLp ⬝ᵥ (S *ᵥ u.ofLp)) := by
  have ha : (law B.n).real (B.event C) = p := (mass_preimage B.T hS B.direction_sq C).trans hm
  unfold Original.ratio
  rw [mean_preimage B.T hS B.direction_sq, B.mu_eq hS]
  simp only [← map_sub, B.projected_T]
  exact congrArg (· / (u.ofLp ⬝ᵥ (S *ᵥ u.ofLp))) (projected_variance hp ha (B.direction u))

theorem ratios_eq :
    Original.ratios S p C = directions (covariance p (B.event C)) := by
  ext r
  constructor
  · rintro ⟨u, hu, rfl⟩
    let s := u.ofLp ⬝ᵥ (S *ᵥ u.ofLp)
    have hs : 0 < s := denominator_pos hS hu
    have hr : √s ^ 2 = s := Real.sq_sqrt hs.le
    refine ⟨fun i => B.direction u i / √s, ?_, ?_⟩
    · simp_rw [div_pow, ← Finset.sum_div, hr, B.direction_norm]
      exact div_self hs.ne'
    · rw [B.ratio_eq hS hp hm, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      simp_rw [← mul_div_assoc, ← Finset.sum_div]
      rw [div_mul_div_comm, ← pow_two, hr]
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨u, rfl⟩ := B.direction.surjective z
    refine ⟨u, ?_, ?_⟩
    · rintro rfl
      simp at hz
    · rw [B.ratio_eq hS hp hm, ← B.direction_norm, hz, div_one]

theorem worst_eq : Original.worst S p C = V p (B.event C) := by
  unfold Original.worst V
  rw [B.ratios_eq hS hp hm]

theorem constraint_iff (τ : ℝ) :
    Original.worst S p C ≤ τ ↔ V p (B.event C) ≤ τ := by
  rw [B.worst_eq hS hp hm]

theorem worst_eq_maxEigenvalue :
    letI := B.coord_nonempty
    Original.worst S p C =
      Finset.univ.sup' Finset.univ_nonempty (covariance_isHermitian p (B.event C)).eigenvalues := by
  let := B.coord_nonempty
  exact (B.worst_eq hS hp hm).trans (V_eq_maxEigenvalue _ _)

theorem all_ratios_le_iff (τ : ℝ) :
    (∀ u, u ≠ 0 → Original.ratio S p C u ≤ τ) ↔ V p (B.event C) ≤ τ := by
  let _ := B.coord_nonempty
  have hg : IsGreatest (Original.ratios S p C) (V p (B.event C)) := by
    rw [B.ratios_eq hS hp hm, V_eq_maxEigenvalue]
    exact maxEigenvalue_isGreatest _ _
  constructor
  · intro h
    obtain ⟨u, hu, he⟩ := hg.1
    exact he ▸ h u hu
  · exact fun h u hu => (hg.2 ⟨u, hu, rfl⟩).trans h

end SpectralMap
end Rerandomization.Gaussian
