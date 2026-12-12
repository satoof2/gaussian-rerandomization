module

public import Rerandomization.GaussianModel
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section
noncomputable section

open Matrix Set
open scoped Classical RealInnerProductSpace

namespace Rerandomization.Gaussian

variable {ι : Type} [Fintype ι] {n : ι → ℕ}

def covarianceMatrix (p : ℝ) (A : Set (BlockCoord n → ℝ)) :
    Matrix (BlockCoord n) (BlockCoord n) ℝ := Matrix.of (covariance p A)

theorem covariance_symm (p : ℝ) (A : Set (BlockCoord n → ℝ)) (i j : BlockCoord n) :
    covariance p A i j = covariance p A j i := by
  simp only [covariance, mul_comm]

theorem covariance_isHermitian (p : ℝ) (A : Set (BlockCoord n → ℝ)) :
    (covarianceMatrix p A).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, star_trivial]
  exact covariance_symm p A j i

variable [Nonempty (BlockCoord n)]

/-- A unit eigenvector attains the largest Rayleigh quotient, including in a
repeated top eigenspace. No symmetry of the event is needed. -/
theorem maxEigenvalue_isGreatest (p : ℝ) (A : Set (BlockCoord n → ℝ)) :
    IsGreatest (directions (covariance p A))
      (Finset.univ.sup' Finset.univ_nonempty (covariance_isHermitian p A).eigenvalues) := by
  let K := covarianceMatrix p A
  have hK : K.IsHermitian := covariance_isHermitian p A
  let B := hK.eigenvectorBasis
  let eig := hK.eigenvalues
  let m := Finset.univ.sup' Finset.univ_nonempty eig
  have dot (u v : EuclideanSpace ℝ (BlockCoord n)) :
      ⟪u, v⟫ = v.ofLp ⬝ᵥ u.ofLp := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  constructor
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty eig
    have hn : (B i).ofLp ⬝ᵥ (B i).ofLp = 1 := (dot _ _).symm.trans (B.inner_eq_one i)
    refine ⟨(B i).ofLp, by simpa only [dotProduct, sq] using hn, ?_⟩
    change (B i).ofLp ⬝ᵥ (K *ᵥ (B i).ofLp) = m
    have he : K *ᵥ (B i).ofLp = eig i • (B i).ofLp := hK.mulVec_eigenvectorBasis i
    rw [he, dotProduct_smul, hn, smul_eq_mul, mul_one]
    exact hi.symm
  · rintro _ ⟨z, hz, rfl⟩
    let u : EuclideanSpace ℝ (BlockCoord n) := WithLp.toLp 2 z
    have hu : ⟪u, u⟫ = 1 := by
      rw [dot]
      change z ⬝ᵥ z = 1
      simpa only [dotProduct, sq] using hz
    have he (i) : K.toEuclideanLin (B i) = eig i • B i :=
      congrArg (WithLp.toLp 2) (hK.mulVec_eigenvectorBasis i)
    change u.ofLp ⬝ᵥ (K.toEuclideanLin u).ofLp ≤ m
    rw [← dot, ← B.sum_inner_mul_inner]
    calc
      _ ≤ ∑ i, m * (⟪u, B i⟫ * ⟪B i, u⟫) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [isSymmetric_toEuclideanLin_iff.mpr hK u (B i), he, real_inner_smul_right,
          mul_assoc, real_inner_comm (B i)]
        exact mul_le_mul_of_nonneg_right (Finset.le_sup' eig hi) (mul_self_nonneg _)
      _ = m := by rw [← Finset.mul_sum, B.sum_inner_mul_inner, hu, mul_one]

theorem V_eq_maxEigenvalue (p : ℝ) (A : Set (BlockCoord n → ℝ)) :
    V p A = Finset.univ.sup' Finset.univ_nonempty (covariance_isHermitian p A).eigenvalues :=
  (maxEigenvalue_isGreatest p A).csSup_eq

end Rerandomization.Gaussian
