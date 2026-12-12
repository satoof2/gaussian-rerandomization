module

public import Rerandomization.MomentAlgebra
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section

namespace Rerandomization

open scoped Classical

variable {ι : Type}

abbrev BlockCoord (n : ι → ℕ) := Σ i, Fin (n i)

variable {n : ι → ℕ} {μ : BlockCoord n → ℝ} {M : BlockCoord n → BlockCoord n → ℝ}

/-- Multiplier at coordinate a when flipping coordinate c. -/
noncomputable def flipSign (c a : BlockCoord n) : ℝ := if a = c then -1 else 1

/-- Invariance of conditional first and raw second moments.
These hypotheses are stronger than central symmetry alone. -/
structure MomentSymmetry (μ : BlockCoord n → ℝ) (M : BlockCoord n → BlockCoord n → ℝ) : Prop where
  flipMean : ∀ c a, flipSign c a * μ a = μ a
  flipSecond : ∀ c a b, flipSign c a * flipSign c b * M a b = M a b
  swapMean : ∀ i (j k : Fin (n i)) a, μ (Equiv.swap ⟨i,j⟩ ⟨i,k⟩ a) = μ a
  swapSecond : ∀ i (j k : Fin (n i)) a b,
    let σ := Equiv.swap (α := BlockCoord n) ⟨i,j⟩ ⟨i,k⟩
    M (σ a) (σ b) = M a b

namespace MomentSymmetry

theorem mean_zero (h : MomentSymmetry μ M) (a : BlockCoord n) : μ a = 0 := by
  apply eq_zero_of_neg_eq
  simpa [flipSign] using h.flipMean a a

theorem cross_zero (h : MomentSymmetry μ M) {a b : BlockCoord n} (hab : a ≠ b) :
    M a b = 0 := by
  apply eq_zero_of_neg_eq
  simpa [flipSign, Ne.symm hab] using h.flipSecond a a b

theorem diag_eq (h : MomentSymmetry μ M) (i : ι) (j k : Fin (n i)) :
    M ⟨i,j⟩ ⟨i,j⟩ = M ⟨i,k⟩ ⟨i,k⟩ := by
  simpa using h.swapSecond i j k ⟨i,k⟩ ⟨i,k⟩

variable {F : ℝ} {G : ι → ℝ}

theorem diag_varianceRatio (h : MomentSymmetry μ M)
    (hn : ∀ i, 0 < n i) (hF : 0 < F)
    (htrace : ∀ i, ∑ j : Fin (n i), M ⟨i,j⟩ ⟨i,j⟩ = G i / F)
    (i : ι) (j : Fin (n i)) :
    M ⟨i,j⟩ ⟨i,j⟩ = varianceRatio n F G i := by
  have ht := htrace i
  simp_rw [fun k => h.diag_eq i k j] at ht
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at ht
  apply mul_left_cancel₀ (mul_pos (Nat.cast_pos.mpr (hn i)) hF).ne'
  rw [mul_varianceRatio G hn hF i, mul_right_comm, ht, div_mul_cancel₀ _ hF.ne']

/-- Entrywise covariance of the standardized coordinates. -/
theorem covariance_eq (h : MomentSymmetry μ M)
    (hn : ∀ i, 0 < n i) (hF : 0 < F)
    (htrace : ∀ i, ∑ j : Fin (n i), M ⟨i,j⟩ ⟨i,j⟩ = G i / F)
    (a b : BlockCoord n) :
    M a b - μ a * μ b = if a = b then varianceRatio n F G a.1 else 0 := by
  rw [h.mean_zero a, zero_mul, sub_zero]
  split
  · subst b
    exact h.diag_varianceRatio hn hF htrace a.1 a.2
  · exact h.cross_zero ‹a ≠ b›

end MomentSymmetry

variable [Fintype ι] [Nonempty ι]

noncomputable def maxVarianceRatio (v : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty v

theorem weightedRatio_le_max (v w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hpos : 0 < ∑ i, w i) :
    (∑ i, w i * v i) / (∑ i, w i) ≤ maxVarianceRatio v := by
  apply (div_le_iff₀ hpos).mpr
  rw [mul_comm, Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (Finset.le_sup' v hi) (hw i)

/-- Any positive mass on a maximizing block suffices, including in a tie. -/
theorem weightedRatio_attained (v : ι → ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ j : ι, v j = maxVarianceRatio v ∧
      let w : ι → ℝ := fun i => if i = j then c else 0
      (∀ i, 0 ≤ w i) ∧ 0 < (∑ i, w i) ∧
        (∑ i, w i * v i) / (∑ i, w i) = maxVarianceRatio v := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty v
  refine ⟨j, hj.symm, ?_, ?_, ?_⟩
  · intro i
    dsimp only
    split
    · exact hc.le
    · exact le_rfl
  · simpa using hc
  · simp [ite_mul, maxVarianceRatio, hj, mul_div_cancel_left₀ _ hc.ne']

end Rerandomization
