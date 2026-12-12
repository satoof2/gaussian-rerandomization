import Rerandomization.Contour
import Rerandomization.ContourImplicit

open Set Filter Topology
noncomputable section
namespace Rerandomization.Gaussian.Joint


variable {ι : Type} [Fintype ι] [Nontrivial ι] {n : ι → ℕ} {w : ι → ℝ} {p z : ℝ}
    (hn : ∀ i, 0 < n i) (hw : ∀ i, 0 < w i) (hp : p ∈ Ioo (0:ℝ) 1)
    (hinj : Function.Injective w)

include hinj

local notation "D" => model hn hw hp
local notation "Xq" => xAt hn hw hp
local notation "Lq" => Contour.loss w (fun i => Function.uncurry (G n w i)) p (xAt hn hw hp)

/-- The loss formula holds even on the rays bounding the normalized interval. -/
theorem branch_loss_deriv (hz : 0 < z) :
    let x := Xq z
    let fx := deriv (fun t => F n w t (z*x)) x
    let fy := deriv (F n w x) (z*x)
    HasDerivAt Lq (((z*x*fx - ∑ i, w i * T n w i x (z*x)) / p) *
      (x * fy / (fx + z * fy))) z := by
  have hx := xAt_pos hn hw hp hz
  have hy := mul_pos hz hx
  obtain ⟨dx, dy⟩ := branch_thresholds hn hw hp hinj hz
  exact Contour.loss_deriv (x := Xq) (G := fun i => Function.uncurry (G n w i))
    (fun i => G_partialData hn hw hinj i hx hy) dx dy (sum_weighted_S hn hw hinj hx hy)

def branch_regular (hz : z ∈ Ioo (D).a (D).b) :
    Contour.Regular (Function.uncurry (F n w)) (fun i => Function.uncurry (G n w i))
      w Xq p z := by
  have hpos : 0 < z := (hw (D).lo).trans hz.1
  have hx := xAt_pos hn hw hp hpos
  have hy := mul_pos hpos hx
  exact {
    fx := deriv (fun t => F n w t (z * Xq z)) (Xq z)
    fy := deriv (F n w (Xq z)) (z * Xq z)
    T := fun i => T n w i (Xq z) (z * Xq z)
    S := fun i => S n w i (Xq z) (z * Xq z)
    xpos := hx
    fypos := fy_pos hn hw hinj hx hpos (i := (D).hi) hz.2
    radial := radial_pos hn hw hinj hx hpos
    branch := (xAt_contDiffAt hn hw hp hinj hpos).differentiableAt one_ne_zero
    level := (eventually_gt_nhds hpos).mono fun _ h => F_xAt hn hw hp h
    prob := F_partialData hn hw hinj hx hy
    moments := fun i => G_partialData hn hw hinj i hx hy
    boundary := sum_weighted_S hn hw hinj hx hy
    deficit := deficit_pos hn hw hinj hx (i := (D).lo) hz.1 }

theorem branch_signs (hz : z ∈ Ioo (D).a (D).b) :
    deriv Xq z < 0 ∧ 0 < deriv Lq z := by
  let d := branch_regular hn hw hp hinj hz
  obtain ⟨dx, dy⟩ := Contour.thresholds d.branch d.prob d.level d.radial
  exact Contour.interior_signs dx (Contour.loss_deriv d.moments dx dy d.boundary)
    d.xpos d.fypos d.radial hp.1 d.deficit

theorem branch_directions :
    StrictAntiOn Xq (Icc (D).a (D).b) ∧ StrictMonoOn Lq (Icc (D).a (D).b) := by
  have hz : Icc (D).a (D).b ⊆ Ioi (0:ℝ) := fun _ h => (hw (D).lo).trans_le h.1
  apply Contour.directions ∅ ((continuousOn_xAt hn hw hp).mono hz)
  · exact fun _ h => (branch_loss_deriv hn hw hp hinj (hz h)).continuousAt.continuousWithinAt
  · exact fun _ h _ => branch_signs hn hw hp hinj h

end Rerandomization.Gaussian.Joint
