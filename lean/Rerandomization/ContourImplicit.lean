module

public import Rerandomization.ContourQuantile
public import Rerandomization.ContourSigns
public import Rerandomization.JointDifferential
public import Mathlib.Analysis.Calculus.ImplicitContDiff

@[expose] public section
open Set Filter Topology
noncomputable section
namespace Rerandomization.Gaussian.Joint


private theorem invertible_second {f : ℝ × ℝ → ℝ} {z x d : ℝ}
    (hc : ContDiffAt ℝ 1 f (z,x)) (hd : HasDerivAt (fun t => f (z,t)) d x)
    (hp : 0 < d) :
    ((fderiv ℝ f (z,x)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)).IsInvertible := by
  have he : fderiv ℝ f (z,x) (0,1) = d :=
    ((hc.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_const x z).prodMk (hasDerivAt_id' x))).unique hd
  refine ⟨(LinearEquiv.smulOfNeZero ℝ ℝ d hp.ne').toContinuousLinearEquiv, ?_⟩
  apply ContinuousLinearMap.ext
  intro t
  change d * t = fderiv ℝ f (z,x) (0,t)
  rw [show ((0,t) : ℝ × ℝ) = t • ((0,1) : ℝ × ℝ) by simp, map_smul, he, smul_eq_mul, mul_comm]

variable {ι : Type} [Fintype ι] [Nontrivial ι] {n : ι → ℕ} {w : ι → ℝ} {p z : ℝ}
    (hn : ∀ i, 0 < n i) (hw : ∀ i, 0 < w i) (hp : p ∈ Ioo (0:ℝ) 1)
    (hinj : Function.Injective w)

include hinj

theorem xAt_contDiffAt (hz : 0 < z) : ContDiffAt ℝ 1 (xAt hn hw hp) z := by
  let x := xAt hn hw hp z
  let Φ : ℝ × ℝ → ℝ := fun q => F n w q.2 (q.1 * q.2)
  have hx : 0 < x := xAt_pos hn hw hp hz
  have hy := mul_pos hz hx
  let g : ℝ × ℝ → ℝ × ℝ := fun q => (q.2, q.1 * q.2)
  have hg : ContDiffAt ℝ 1 g (z,x) := contDiffAt_snd.prodMk (contDiffAt_fst.mul contDiffAt_snd)
  have hf : ContDiffAt ℝ 1 (Function.uncurry (F n w)) (g (z,x)) :=
    F_contDiffAt hn hw hinj hx hy
  have hc : ContDiffAt ℝ 1 Φ (z,x) := hf.comp (z,x) hg
  have hd : HasDerivAt (fun t => Φ (z,t))
      (deriv (fun t => F n w t (z*x)) x + z * deriv (F n w x) (z*x)) x := by
    have h := Contour.chain (x := fun t => t) (y := fun t => z*t)
      (F_partialData hn hw hinj hx hy) (hasDerivAt_id' x) ((hasDerivAt_id' x).const_mul z)
    simpa only [mul_one, one_mul, mul_comm, Function.uncurry, Φ] using h
  have hi := invertible_second hc hd (radial_pos hn hw hinj hx hz)
  let ψ := hc.implicitFunction one_ne_zero hi
  have hψ : ContDiffAt ℝ 1 ψ z := hc.contDiffAt_implicitFunction one_ne_zero hi
  have he : ψ z = x := hc.implicitFunction_apply_self one_ne_zero hi
  have hpos : 0 < ψ z := he.symm ▸ hx
  apply hψ.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hz, hψ.continuousAt.eventually (lt_mem_nhds hpos),
    hc.eventually_apply_implicitFunction one_ne_zero hi] with r hr hrp heq
  exact (xAt_unique hn hw hp hr hrp (heq.trans (F_xAt hn hw hp hz))).symm

theorem yAt_contDiffAt (hz : 0 < z) : ContDiffAt ℝ 1 (yAt hn hw hp) z :=
  contDiffAt_id.mul (xAt_contDiffAt hn hw hp hinj hz)

theorem branch_thresholds (hz : 0 < z) :
    let x := xAt hn hw hp z
    let fx := deriv (fun t => F n w t (z*x)) x
    let fy := deriv (F n w x) (z*x)
    HasDerivAt (xAt hn hw hp) (-(x * fy) / (fx + z * fy)) z ∧
    HasDerivAt (yAt hn hw hp) (x * fx / (fx + z * fy)) z := by
  have hx := xAt_pos hn hw hp hz
  exact Contour.thresholds ((xAt_contDiffAt hn hw hp hinj hz).differentiableAt one_ne_zero)
    (F_partialData hn hw hinj hx (mul_pos hz hx))
    ((eventually_gt_nhds hz).mono fun _ h => F_xAt hn hw hp h)
    (radial_pos hn hw hinj hx hz)

end Rerandomization.Gaussian.Joint
