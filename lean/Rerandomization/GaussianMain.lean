module

public import Rerandomization.GaussianModel
public import Rerandomization.GaussianRadial

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace Rerandomization.Gaussian
open Duality

variable {ι : Type} [Fintype ι] [Nonempty ι] {n : ι → ℕ} {w : ι → ℝ} {p : ℝ}
    (hn : ∀ i, 0 < n i) (hw : ∀ i, 0 < w i) (hp : p ∈ Ioo (0:ℝ) 1)

theorem model_radialLaw : (model hn hw hp).RadialLaw :=
  radialLaw _ rfl rfl

attribute [local instance] full_support

/-- All regimes of the symmetric theorem for whitened standard Gaussian coordinates. -/
theorem main_theorem : (model hn hw hp).MainResult :=
  (model hn hw hp).main_theorem (model_radialLaw hn hw hp)

/-- The variance threshold is necessary and sufficient. At every feasible cap
one floor attains the minimum, uniquely up to Gaussian null sets. -/
theorem optimal_floor (τ : ℝ) :
    let D := model hn hw hp
    ((∃ A, SymmetricMass (law n) p A ∧ V p A ≤ τ) ↔ D.mp ≤ τ) ∧
    (D.mp ≤ τ → ∃ c ∈ Icc D.a D.b, D.Optimal τ c ∧
      ∀ A, SymmetricMass (law n) p A → V p A ≤ τ →
        mean (law n) p (D.B c) (form n w) ≤ mean (law n) p A (form n w) ∧
        (mean (law n) p A (form n w) ≤ mean (law n) p (D.B c) (form n w) →
          A =ᵐ[law n] D.B c)) := by
  have h := main_theorem hn hw hp
  refine ⟨h.feasible τ, fun ht => ?_⟩
  obtain ⟨c, hc, ho⟩ := h.optimum τ ht
  exact ⟨c, hc, ho, fun A hA hv => ho.2.2 A ⟨hA, hv⟩⟩


/-- With one block the ball stays optimal at every feasible cap. -/
theorem one_block [Subsingleton ι] :
    let D := model hn hw hp
    D.M D.a = D.mp ∧ ∀ τ, D.mp ≤ τ → D.Optimal τ D.b := by
  let D := model hn hw hp
  have h := main_theorem hn hw hp
  have he : D.a = D.b := congrArg D.lam (Subsingleton.elim D.lo D.hi)
  have hm := (h.isotropic he).1
  refine ⟨hm, fun τ hτ => ?_⟩
  exact he ▸ h.inactive τ (hm.trans_le hτ)

/-- Two different weights give a nonempty interior regime. The midpoint
cap in that regime has a unique calibrating floor and an attained optimum. -/
theorem interior_midpoint {i j : ι} (hij : w i < w j) :
    let D := model hn hw hp
    let τ := (D.mp + D.M D.a) / 2
    τ ∈ Ioo D.mp (D.M D.a) ∧ ∃ c ∈ Ioo D.a D.b,
      D.M c = τ ∧ D.Optimal τ c ∧ ∀ d ∈ Icc D.a D.b, D.M d = τ → d = c := by
  let D := model hn hw hp
  have h := main_theorem hn hw hp
  have hab : D.a < D.b := (D.lower i).trans_lt (hij.trans_le (D.upper j))
  have hm : D.mp < D.M D.a := h.endpoints.1.symm.trans_lt
    (h.decreasing hab (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab)
  have ht : (D.mp + D.M D.a) / 2 ∈ Ioo D.mp (D.M D.a) := ⟨by linarith, by linarith⟩
  exact ⟨ht, h.interior _ ht⟩

end Rerandomization.Gaussian
