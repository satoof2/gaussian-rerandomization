module

public import Rerandomization.JointRegularity
public import Rerandomization.ContourCalculus
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.ContDiff.Defs

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Rerandomization.Gaussian.Joint

open ContinuousLinearMap

/-- Pass from continuous scalar partials on an open set to both interfaces
used by the contour calculus and the implicit function theorem. -/
theorem differential_of_partials {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {f fx fy : ℝ → ℝ → ℝ}
    (hx : ∀ p ∈ U, HasDerivAt (fun t => f t p.2) (fx p.1 p.2) p.1)
    (hy : ∀ p ∈ U, HasDerivAt (f p.1) (fy p.1 p.2) p.2)
    (cx : ContinuousOn (Function.uncurry fx) U)
    (cy : ContinuousOn (Function.uncurry fy) U)
    {p : ℝ × ℝ} (hp : p ∈ U) :
    Contour.PartialData (Function.uncurry f) p (fx p.1 p.2) (fy p.1 p.2) ∧
      ContDiffAt ℝ 1 (Function.uncurry f) p := by
  let L := fun x y => toSpanSingleton ℝ (fx x y)
  let R := fun x y => toSpanSingleton ℝ (fy x y)
  have c : Continuous (fun a : ℝ => toSpanSingleton ℝ a) :=
    (smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)).continuous
  have cl : ContinuousOn (Function.uncurry L) U := c.comp_continuousOn cx
  have cr : ContinuousOn (Function.uncurry R) U := c.comp_continuousOn cy
  let D := fun q : ℝ × ℝ => (L q.1 q.2).coprod (R q.1 q.2)
  have hd (q) (hq : q ∈ U) : HasFDerivAt (Function.uncurry f) (D q) q := by
    have he := hU.mem_nhds hq
    exact (hasStrictFDerivAt_uncurry_coprod (f := f) (f₁ := L) (f₂ := R)
      ((eventually_mem_set.mpr he).mono fun v hv => (hx v hv).hasFDerivAt)
      ((eventually_mem_set.mpr he).mono fun v hv => (hy v hv).hasFDerivAt)
      (cl.continuousAt he) (cr.continuousAt he)).hasFDerivAt
  refine ⟨⟨D p, hd p hp, ?_⟩, contDiffAt_one_iff.mpr
    ⟨D, U, hU.mem_nhds hp, cl.continuousLinearMapCoprod cr, hd⟩⟩
  intro u v
  simp [D, L, R, mul_comm]

variable {ι : Type} [Fintype ι] [Nontrivial ι] {n : ι → ℕ} {w : ι → ℝ}
    (hn : ∀ i, 0 < n i) (hw : ∀ i, 0 < w i) (hinj : Function.Injective w)
    {x y : ℝ}

include hn hw hinj

private theorem F_differential (hx : 0 < x) (hy : 0 < y) :
    Contour.PartialData (Function.uncurry (F n w)) (x, y)
      (deriv (fun t => F n w t y) x) (deriv (F n w x) y) ∧
    ContDiffAt ℝ 1 (Function.uncurry (F n w)) (x, y) := by
  classical
  have h := quadrant_partials hn hw hinj
  exact differential_of_partials (f := F n w)
    (fx := fun u v => deriv (fun t => F n w t v) u)
    (fy := fun u v => deriv (F n w u) v) (isOpen_Ioi.prod isOpen_Ioi)
    (fun q hq => (h.fx q hq).differentiableAt.hasDerivAt)
    (fun q hq => (h.fy q hq).differentiableAt.hasDerivAt)
    h.cx h.cy ⟨hx, hy⟩

private theorem G_differential (i : ι) (hx : 0 < x) (hy : 0 < y) :
    Contour.PartialData (Function.uncurry (G n w i)) (x, y)
      (T n w i x y) (S n w i x y) ∧
    ContDiffAt ℝ 1 (Function.uncurry (G n w i)) (x, y) := by
  classical
  have h := quadrant_partials hn hw hinj
  exact differential_of_partials (f := G n w i) (fx := T n w i) (fy := S n w i)
    (isOpen_Ioi.prod isOpen_Ioi) (fun q hq => (h.moments q hq i).gx)
    (fun q hq => (h.moments q hq i).gy) (h.ct i) (h.cs i) ⟨hx, hy⟩

theorem F_partialData (hx : 0 < x) (hy : 0 < y) :
    Contour.PartialData (Function.uncurry (F n w)) (x, y)
      (deriv (fun t => F n w t y) x) (deriv (F n w x) y) :=
  (F_differential hn hw hinj hx hy).1

theorem F_contDiffAt (hx : 0 < x) (hy : 0 < y) :
    ContDiffAt ℝ 1 (Function.uncurry (F n w)) (x, y) :=
  (F_differential hn hw hinj hx hy).2

theorem G_partialData (i : ι) (hx : 0 < x) (hy : 0 < y) :
    Contour.PartialData (Function.uncurry (G n w i)) (x, y)
      (T n w i x y) (S n w i x y) :=
  (G_differential hn hw hinj i hx hy).1

theorem G_contDiffAt (i : ι) (hx : 0 < x) (hy : 0 < y) :
    ContDiffAt ℝ 1 (Function.uncurry (G n w i)) (x, y) :=
  (G_differential hn hw hinj i hx hy).2

theorem sum_weighted_S (hx : 0 < x) (hy : 0 < y) :
    ∑ i, w i * S n w i x y = y * deriv (F n w x) y := by
  classical
  rw [((quadrant_partials hn hw hinj).fy (x, y) ⟨hx, hy⟩).deriv, mul_div_cancel₀ _ hy.ne']

end Rerandomization.Gaussian.Joint
