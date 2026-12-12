import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Rerandomization

-- Exercise the real scalar, multiplicity cast and finite sum used in the moment identities.
theorem sum_weighted_blocks {ι : Type} [Fintype ι] (n : ι → ℕ)
    (lam v : ι → ℝ) (F : ℝ) :
    (∑ i, lam i * ((n i : ℝ) * v i)) * F =
      ∑ i, lam i * ((n i : ℝ) * v i * F) := by
  simp only [Finset.sum_mul, mul_assoc]

#print axioms sum_weighted_blocks

end Rerandomization
