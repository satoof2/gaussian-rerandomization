module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

public section

namespace Rerandomization

variable {ι : Type}

/-- G is the unnormalized truncated first moment of each block. -/
noncomputable def varianceRatio (n : ι → ℕ) (F : ℝ) (G : ι → ℝ) (i : ι) : ℝ :=
  G i / ((n i : ℝ) * F)

/-- Trace loss for block variances v and eigenvalues lam. -/
noncomputable def momentLoss [Fintype ι] (n : ι → ℕ) (lam v : ι → ℝ) : ℝ :=
  ∑ i, (n i : ℝ) * lam i * v i

variable {n : ι → ℕ} {F : ℝ}

private theorem normalizer_ne_zero (hn : ∀ i, 0 < n i) (hF : 0 < F) (i : ι) :
    (n i : ℝ) * F ≠ 0 :=
  (mul_pos (Nat.cast_pos.mpr (hn i)) hF).ne'

theorem mul_varianceRatio (G : ι → ℝ) (hn : ∀ i, 0 < n i) (hF : 0 < F) (i : ι) :
    (n i : ℝ) * F * varianceRatio n F G i = G i := by
  rw [varianceRatio, mul_div_cancel₀ _ (normalizer_ne_zero hn hF i)]

theorem momentLoss_eq_sum_div [Fintype ι] (lam G : ι → ℝ)
    (hn : ∀ i, 0 < n i) (hF : 0 < F) :
    momentLoss n lam (varianceRatio n F G) = (∑ i, lam i * G i) / F := by
  apply (eq_div_iff hF.ne').mpr
  rw [momentLoss, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    _ = lam i * ((n i : ℝ) * F * varianceRatio n F G i) := by ac_rfl
    _ = lam i * G i := by rw [mul_varianceRatio G hn hF i]

/-- The boundary identity is supplied separately for this block. -/
theorem varianceRatio_of_boundary {G lam T S : ι → ℝ}
    (hn : ∀ i, 0 < n i) (hF : 0 < F) (i : ι)
    (hG : G i = (n i : ℝ) * F - 2 * (T i + lam i * S i)) :
    varianceRatio n F G i = 1 - 2 * (T i + lam i * S i) / ((n i : ℝ) * F) := by
  rw [varianceRatio, hG, sub_div, div_self (normalizer_ne_zero hn hF i)]

end Rerandomization
