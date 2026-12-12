module

public import Rerandomization.MomentAlgebra
public import Rerandomization.MomentBoundary
public import Rerandomization.MomentCovariance

public section

namespace Rerandomization

open MeasureTheory MomentBoundary

variable {ι : Type} {n : ι → ℕ} {F : ℝ} {lam T S : ι → ℝ}

/-- Apply the one-block integral identity at the chosen thresholds.
The other blocks may have a different integration space for each i. -/
theorem varianceRatio_of_integrals {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {x y : ℝ} {G : ι → ℝ → ℝ → ℝ} {a b : Ω → ℝ}
    (hn : ∀ i, 0 < n i) (hF : 0 < F) (i : ι)
    (hl : 0 < lam i) (hne : ∀ᵐ w ∂ν, a w ≠ b w)
    (hc : Integrable (fun w => C (n i) (cap (a w) (b w))) ν)
    (hx : Integrable (fun w => active (n i) (a w) (b w)) ν)
    (hy : Integrable (fun w => active (n i) (b w) (a w)) ν)
    (hf : F = ∫ w, C (n i) (cap (a w) (b w)) ∂ν)
    (hg : G i x y = ∫ w, J (n i) (cap (a w) (b w)) ∂ν)
    (gx : HasDerivAt (fun t => G i t y) (T i) x) (gy : HasDerivAt (G i x) (S i) y)
    (dx : HasDerivAt (fun t => G i t y) (∫ w, active (n i) (a w) (b w) ∂ν) x)
    (dy : HasDerivAt (G i x) ((∫ w, active (n i) (b w) (a w) ∂ν) / lam i) y) :
    varianceRatio n F (fun k => G k x y) i =
      1 - 2 * (T i + lam i * S i) / ((n i : ℝ) * F) := by
  apply varianceRatio_of_boundary hn hF i
  exact MomentBoundary.identity (G := G i) (hn i) hl hne hc hx hy hf hg gx gy dx dy

/-- Identify the common diagonal entry with the boundary formula. -/
theorem MomentSymmetry.diag_of_boundary {μ : BlockCoord n → ℝ}
    {M : BlockCoord n → BlockCoord n → ℝ} {G : ι → ℝ}
    (h : MomentSymmetry μ M) (hn : ∀ i, 0 < n i) (hF : 0 < F)
    (htrace : ∀ i, ∑ j : Fin (n i), M ⟨i,j⟩ ⟨i,j⟩ = G i / F)
    (i : ι) (j : Fin (n i))
    (hG : G i = (n i : ℝ) * F - 2 * (T i + lam i * S i)) :
    M ⟨i,j⟩ ⟨i,j⟩ = 1 - 2 * (T i + lam i * S i) / ((n i : ℝ) * F) := by
  exact (h.diag_varianceRatio hn hF htrace i j).trans
    (varianceRatio_of_boundary hn hF i hG)

end Rerandomization
