module

public import Rerandomization.Gaussian
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Matrix Set Filter
open scoped RealInnerProductSpace
namespace Rerandomization.Gaussian

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ}
    (T : (BlockCoord n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d))

theorem inner_map_eq_sum (u : EuclideanSpace ℝ (Fin d)) (x : BlockCoord n → ℝ) :
    ⟪T x, u⟫ = ∑ j, ⟪u, T (Pi.single j 1)⟫ * x j := by
  have hx : x = ∑ j, x j • (Pi.single j 1 : BlockCoord n → ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, real_inner_smul_left, real_inner_comm, mul_comm]

variable (hS : S.PosDef) (hT : ∀ u : EuclideanSpace ℝ (Fin d),
    (∑ j : BlockCoord n, ⟪u, T (Pi.single j 1)⟫ ^ 2) = u.ofLp ⬝ᵥ (S *ᵥ u.ofLp))
include hS hT

theorem map_law : (law n).map T = multivariateGaussian 0 S := by
  apply Measure.ext_of_charFun
  ext u
  let v : EuclideanSpace ℝ (BlockCoord n) :=
    WithLp.toLp 2 (fun j => ⟪u, T (Pi.single j 1)⟫)
  have hv : ‖v‖ ^ 2 = u.ofLp ⬝ᵥ (S *ᵥ u.ofLp) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact hT u
  calc
    _ = charFun (stdGaussian (EuclideanSpace ℝ (BlockCoord n))) v := by
      rw [← map_pi_eq_stdGaussian, charFun_apply, charFun_apply,
        integral_map T.continuous.measurable.aemeasurable
          (Measurable.aestronglyMeasurable (by fun_prop)),
        integral_map (Measurable.aemeasurable (by fun_prop))
          (Measurable.aestronglyMeasurable (by fun_prop))]
      apply integral_congr_ae
      filter_upwards with x
      rw [inner_map_eq_sum, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rfl
    _ = _ := by
      rw [charFun_stdGaussian, charFun_multivariateGaussian hS.posSemidef]
      simp [← Complex.ofReal_pow, hv, neg_div]

theorem map_original :
    (multivariateGaussian 0 S).map T.symm = law n := by
  rw [← map_law T hS hT, Measure.map_map T.symm.continuous.measurable T.continuous.measurable]
  simp [Function.comp_def]

theorem preserving_law : MeasurePreserving T (law n) (multivariateGaussian 0 S) :=
  ⟨T.continuous.measurable, map_law T hS hT⟩

theorem preserving_original : MeasurePreserving T.symm (multivariateGaussian 0 S) (law n) :=
  ⟨T.symm.continuous.measurable, map_original T hS hT⟩

variable (C D : Set (EuclideanSpace ℝ (Fin d))) (A B : Set (BlockCoord n → ℝ))

theorem mass_preimage :
    (law n).real (T ⁻¹' C) = (multivariateGaussian 0 S).real C := by
  rw [← map_law T hS hT, measureReal_def, measureReal_def]
  exact congrArg ENNReal.toReal
    (T.toHomeomorph.toMeasurableEquiv.measurableEmbedding.map_apply (law n) C).symm

theorem mass_original :
    (multivariateGaussian 0 S).real (T.symm ⁻¹' A) = (law n).real A := by
  rw [← mass_preimage T hS hT]
  simp [preimage_preimage]

theorem ae_preimage_iff :
    T ⁻¹' C =ᵐ[law n] T ⁻¹' D ↔ C =ᵐ[multivariateGaussian 0 S] D := by
  rw [← map_law T hS hT]
  exact (T.toHomeomorph.toMeasurableEquiv.measurableEmbedding.ae_map_iff
    (μ := law n) (p := fun y => y ∈ C ↔ y ∈ D)).symm

theorem ae_original_iff :
    T.symm ⁻¹' A =ᵐ[multivariateGaussian 0 S] T.symm ⁻¹' B ↔ A =ᵐ[law n] B := by
  rw [← ae_preimage_iff T hS hT]
  simp [preimage_preimage]

theorem realize_event {A : Set (BlockCoord n → ℝ)} (ha : MeasurableSet A) :
    MeasurableSet (T.symm ⁻¹' A) ∧ T ⁻¹' (T.symm ⁻¹' A) = A ∧
      (multivariateGaussian 0 S).real (T.symm ⁻¹' A) = (law n).real A :=
  ⟨ha.preimage T.symm.continuous.measurable, by simp [preimage_preimage],
    mass_original T hS hT A⟩

variable {E : Type} [NormedAddCommGroup E]

theorem integrable_preimage_iff (f : EuclideanSpace ℝ (Fin d) → E) :
    Integrable (f ∘ T) (law n) ↔ Integrable f (multivariateGaussian 0 S) :=
  (preserving_law T hS hT).integrable_comp_emb T.toHomeomorph.toMeasurableEquiv.measurableEmbedding

variable [NormedSpace ℝ E]

theorem setIntegral_preimage (f : EuclideanSpace ℝ (Fin d) → E) :
    (∫ y in C, f y ∂multivariateGaussian 0 S) = ∫ x in T ⁻¹' C, f (T x) ∂law n := by
  rw [← map_law T hS hT]
  exact setIntegral_map_equiv T.toHomeomorph.toMeasurableEquiv f C

theorem setIntegral_original (f : (BlockCoord n → ℝ) → E) :
    (∫ x in A, f x ∂law n) = ∫ y in T.symm ⁻¹' A, f (T.symm y) ∂multivariateGaussian 0 S := by
  rw [← map_original T hS hT]
  exact setIntegral_map_equiv T.symm.toHomeomorph.toMeasurableEquiv f A

theorem mean_preimage (p : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    Duality.mean (multivariateGaussian 0 S) p C f =
      Duality.mean (law n) p (T ⁻¹' C) (fun x => f (T x)) := by
  unfold Duality.mean
  rw [setIntegral_preimage T hS hT]

theorem mean_original (p : ℝ) (f : (BlockCoord n → ℝ) → ℝ) :
    Duality.mean (law n) p A f =
      Duality.mean (multivariateGaussian 0 S) p (T.symm ⁻¹' A) (fun y => f (T.symm y)) := by
  unfold Duality.mean
  rw [setIntegral_original T hS hT]

end Rerandomization.Gaussian
