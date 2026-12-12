module

public import Mathlib.Analysis.Matrix.PosDef
public import Rerandomization.GaussianMain

@[expose] public section
noncomputable section
open Matrix
open scoped RealInnerProductSpace

namespace Rerandomization.Gaussian

variable {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}

/-- Ordered distinct variances, with a basis indexed by their full fibers. -/
structure SpectralMap (S : Matrix (Fin d) (Fin d) ℝ) where
  k : ℕ
  hk : 0 < k
  n : Fin k → ℕ
  w : Fin k → ℝ
  hn : ∀ i, 0 < n i
  hw : ∀ i, 0 < w i
  sorted : StrictMono w
  dim : ∑ i, n i = d
  basis : OrthonormalBasis (BlockCoord n) ℝ (EuclideanSpace ℝ (Fin d))
  eigen : ∀ j, S *ᵥ ⇑(basis j) = w j.1 • ⇑(basis j)

namespace SpectralMap

def ofPosDef [NeZero d] (h : S.PosDef) : SpectralMap S := by
  classical
  let f := h.1.eigenvalues
  let s := Finset.univ.image f
  let e := s.orderIsoOfFin rfl
  let g : Fin d → Fin s.card := fun j => e.symm ⟨f j, Finset.mem_image_of_mem f
    (Finset.mem_univ j)⟩
  have eg (j) : (e (g j)).val = f j := by simp [g]
  have onto : Function.Surjective g := by
    intro i
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (e i).property
    exact ⟨j, e.injective (Subtype.ext ((eg j).trans hj))⟩
  let n := fun i => Fintype.card {j // g j = i}
  let a := fun i => (Fintype.equivFin {j // g j = i}).symm
  let b : BlockCoord n ≃ Fin d :=
    (Equiv.sigmaCongrRight a).trans (Equiv.sigmaFiberEquiv g)
  refine ⟨s.card, Finset.card_pos.mpr (Finset.univ_nonempty.image f), n,
    fun i => (e i).val, ?_, ?_, fun _ _ hij => e.strictMono hij, ?_,
    h.1.eigenvectorBasis.reindex b.symm, ?_⟩
  · intro i
    obtain ⟨j, hj⟩ := onto i
    exact Fintype.card_pos_iff.mpr ⟨⟨j, hj⟩⟩
  · intro i
    obtain ⟨j, rfl⟩ := onto i
    rw [eg]
    exact h.eigenvalues_pos j
  · simpa only [BlockCoord, Fintype.card_sigma, Fintype.card_fin] using Fintype.card_congr b
  · intro j
    have hj : g (b j) = j.1 := (a j.1 j.2).property
    rw [OrthonormalBasis.reindex_apply, Equiv.symm_symm, h.1.mulVec_eigenvectorBasis,
      ← show (e j.1).val = h.1.eigenvalues (b j) from hj ▸ eg (b j)]

variable (B : SpectralMap S)

def scale : (BlockCoord B.n → ℝ) ≃L[ℝ] (BlockCoord B.n → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun x j => √(B.w j.1) * x j
    invFun := fun x j => x j / √(B.w j.1)
    left_inv := by
      intro x
      funext j
      exact mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (B.hw j.1)).ne'
    right_inv := by
      intro x
      funext j
      exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr (B.hw j.1)).ne'
    map_add' := by intro x y; funext j; exact mul_add _ _ _
    map_smul' := by intro c x; funext j; exact mul_left_comm _ c _ }

def coords : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (BlockCoord B.n → ℝ) :=
  B.basis.repr.toContinuousLinearEquiv.trans (PiLp.continuousLinearEquiv 2 ℝ _)

def T := B.scale.trans B.coords.symm

def direction := B.coords.trans B.scale

theorem T_apply (x : BlockCoord B.n → ℝ) :
    B.T x = ∑ j, (√(B.w j.1) * x j) • B.basis j :=
  (B.basis.sum_repr_symm (WithLp.toLp 2 (B.scale x))).symm

theorem T_symm_apply (u : EuclideanSpace ℝ (Fin d)) (j : BlockCoord B.n) :
    B.T.symm u j = ⟪B.basis j, u⟫ / √(B.w j.1) := by
  rw [← B.basis.repr_apply_apply]
  rfl

theorem direction_apply (u : EuclideanSpace ℝ (Fin d)) (j : BlockCoord B.n) :
    B.direction u j = ⟪u, B.T (Pi.single j 1)⟫ := by
  change √(B.w j.1) * B.basis.repr u j = _
  rw [B.T_apply, Finset.sum_eq_single j, Pi.single_eq_same, mul_one,
    real_inner_smul_right, B.basis.repr_apply_apply, real_inner_comm]
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · simp

private theorem quadratic (A : Matrix (Fin d) (Fin d) ℝ) (v : BlockCoord B.n → ℝ)
    (hv : ∀ j, A *ᵥ ⇑(B.basis j) = v j • ⇑(B.basis j)) (u : EuclideanSpace ℝ (Fin d)) :
    u.ofLp ⬝ᵥ (A *ᵥ u.ofLp) = ∑ j, v j * (B.basis.repr u j) ^ 2 := by
  have he (j) : A.toEuclideanLin (B.basis j) = v j • B.basis j :=
    congrArg (WithLp.toLp 2) (hv j)
  have hi : u.ofLp ⬝ᵥ (A *ᵥ u.ofLp) = ⟪A.toEuclideanLin u, u⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rfl
  rw [hi]
  conv_lhs => lhs; arg 2; rw [← B.basis.sum_repr u]
  rw [map_sum, sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, he, real_inner_smul_left, real_inner_smul_left,
    B.basis.repr_apply_apply]
  ring

theorem direction_sq (u : EuclideanSpace ℝ (Fin d)) :
    (∑ j : BlockCoord B.n, ⟪u, B.T (Pi.single j 1)⟫ ^ 2) =
      u.ofLp ⬝ᵥ (S *ᵥ u.ofLp) := by
  rw [B.quadratic S (fun j => B.w j.1) B.eigen]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← B.direction_apply]
  change (√(B.w j.1) * B.basis.repr u j) ^ 2 = _
  rw [mul_pow, Real.sq_sqrt (B.hw j.1).le]

theorem repr_T (x : BlockCoord B.n → ℝ) (j : BlockCoord B.n) :
    B.basis.repr (B.T x) j = √(B.w j.1) * x j := by
  exact congrFun (B.coords.apply_symm_apply (B.scale x)) j

theorem norm_T_sq (x : BlockCoord B.n → ℝ) :
    ‖B.T x‖ ^ 2 = form B.n B.w x := by
  rw [← real_inner_self_eq_norm_sq, ← B.basis.sum_inner_mul_inner, form_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_comm (B.basis j), ← B.basis.repr_apply_apply, B.repr_T,
    ← sq, mul_pow, Real.sq_sqrt (B.hw j.1).le]

theorem inv_eigen (h : S.PosDef) (j : BlockCoord B.n) :
    S⁻¹ *ᵥ ⇑(B.basis j) = (B.w j.1)⁻¹ • ⇑(B.basis j) := by
  have he := congrArg (S⁻¹.mulVec) (B.eigen j)
  rw [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det S).mp h.isUnit),
    one_mulVec, mulVec_smul] at he
  exact (inv_smul_eq_iff₀ (B.hw j.1).ne').mpr he |>.symm

theorem mahalanobis_T (h : S.PosDef) (x : BlockCoord B.n → ℝ) :
    (B.T x).ofLp ⬝ᵥ (S⁻¹ *ᵥ (B.T x).ofLp) = ∑ i, block B.n i x := by
  rw [B.quadratic S⁻¹ (fun j => (B.w j.1)⁻¹) (B.inv_eigen h), sum_block]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [B.repr_T, mul_pow, Real.sq_sqrt (B.hw j.1).le, inv_mul_cancel_left₀ (B.hw j.1).ne']

end SpectralMap
end Rerandomization.Gaussian
