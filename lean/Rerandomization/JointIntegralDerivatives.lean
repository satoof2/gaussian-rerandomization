module

public import Rerandomization.JointBlockIntegrals
public import Rerandomization.JointBoundaryBounds
public import Rerandomization.JointSwitchNull
import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace Rerandomization.MomentBoundary

variable {m : ℕ} {r s : ℝ}

theorem hasDerivAt_J (hm : 1 ≤ m) (hr : 0 < r) :
    HasDerivAt (J m) (q m r) r := by
  have hc : ContinuousOn (q m) (Ioi 0) := (continuousOn_q hm).mono Ioi_subset_Ici_self
  exact intervalIntegral.integral_hasDerivAt_right
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mpr
      ((integrable_weighted m).mono_set Ioc_subset_Ioi_self))
    (hc.stronglyMeasurableAtFilter isOpen_Ioi r hr)
    (hc.continuousAt (Ioi_mem_nhds hr))

/-- Off the switch and the zero cut, the moving bound is active or locally irrelevant. -/
theorem hasDerivAt_J_cap (hm : 1 ≤ m) (hne : r ≠ s) (hr : r ≠ 0) :
    HasDerivAt (fun t => J m (cap t s)) (active m r s) r := by
  rcases lt_or_gt_of_ne hne with h | h
  · rcases lt_or_gt_of_ne hr with hn | hp
    · rw [active, ite_eq_right (fun e => hn.not_gt e.1)]
      apply (hasDerivAt_const r (J m 0)).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hn] with t ht
      exact congrArg (J m) (max_eq_left ((min_le_left t s).trans (le_of_lt ht)))
    · rw [active, ite_eq_left ⟨hp, h⟩]
      apply (hasDerivAt_J hm hp).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds hp h] with t ht
      simp only [cap, min_eq_left ht.2.le, max_eq_right ht.1.le]
  · rw [active, ite_eq_right (fun e => h.not_gt e.2)]
    apply (hasDerivAt_const r (J m (max 0 s))).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with t ht
    simp only [cap, min_eq_right (le_of_lt ht)]

end Rerandomization.MomentBoundary

namespace Rerandomization.Gaussian.Joint
open MomentBoundary

variable {ι : Type} [Fintype ι] {n : ι → ℕ} {w : ι → ℝ} {i : ι} {x y : ℝ}

def T (n : ι → ℕ) (w : ι → ℝ) (i : ι) (x y : ℝ) :=
  deriv (fun t => G n w i t y) x

def S (n : ι → ℕ) (w : ι → ℝ) (i : ι) (x y : ℝ) :=
  deriv (G n w i x) y

variable [DecidableEq ι] {z : BlockCoord n → ℝ}

theorem section_dx (hn : 0 < n i) (hne : a n i x z ≠ b n w i y z) (ha : a n i x z ≠ 0) :
    HasDerivAt (fun t => J (n i) (cap (a n i t z) (b n w i y z)))
      (active (n i) (a n i x z) (b n w i y z)) x := by
  have h : HasDerivAt (fun t => a n i t z) 1 x := (hasDerivAt_id' x).sub_const _
  simpa only [Function.comp_def, mul_one] using (hasDerivAt_J_cap hn hne ha).comp x h

theorem section_dy (hn : 0 < n i) (hne : a n i x z ≠ b n w i y z) (hb : b n w i y z ≠ 0) :
    HasDerivAt (fun t => J (n i) (cap (a n i x z) (b n w i t z)))
      (active (n i) (b n w i y z) (a n i x z) / w i) y := by
  have h : HasDerivAt (fun t => b n w i t z) (1 / w i) y :=
    ((hasDerivAt_id' y).sub_const _).div_const _
  simpa only [Function.comp_def, cap, min_comm (a n i x z), ← mul_div_assoc, mul_one] using
    (hasDerivAt_J_cap hn hne.symm hb).comp y h

structure Partials (n : ι → ℕ) (w : ι → ℝ) (i : ι) (x y : ℝ) : Prop where
  gx : HasDerivAt (fun t => G n w i t y) (T n w i x y) x
  gy : HasDerivAt (G n w i x) (S n w i x y) y
  dx : HasDerivAt (fun t => G n w i t y)
    (∫ z, active (n i) (a n i x z) (b n w i y z) ∂law n) x
  dy : HasDerivAt (G n w i x)
    ((∫ z, active (n i) (b n w i y z) (a n i x z) ∂law n) / w i) y

theorem Partials.T_eq (h : Partials n w i x y) :
    T n w i x y = ∫ z, active (n i) (a n i x z) (b n w i y z) ∂law n :=
  h.dx.deriv

theorem Partials.S_eq (h : Partials n w i x y) :
    S n w i x y = (∫ z, active (n i) (b n w i y z) (a n i x z) ∂law n) / w i :=
  h.dy.deriv

/-- The exceptional set is allowed to depend on the fixed pair (x,y). -/
theorem partials_of_regular (hn : 0 < n i) (hw : 0 < w i)
    (hr : ∀ᵐ z ∂law n, a n i x z ≠ b n w i y z ∧ a n i x z ≠ 0 ∧ b n w i y z ≠ 0) :
    Partials n w i x y := by
  let f := fun u v z => J (n i) (cap (a n i u z) (b n w i v z))
  have hi (u v) : Integrable (f u v) (law n) :=
    integrable_J_cap hn (continuous_a n i u).measurable (continuous_b n w i v).measurable
  have ha := (continuous_a n i x).measurable
  have hb := (continuous_b n w i y).measurable
  have dx : HasDerivAt (fun t => G n w i t y)
      (∫ z, active (n i) (a n i x z) (b n w i y z) ∂law n) x := by
    simp_rw [G_eq hn hw]
    exact (hasDerivAt_integral_of_dominated_loc_of_lip
      (F := fun t => f t y) (bound := fun _ => qBound (n i)) (x₀ := x)
      univ_mem (Eventually.of_forall fun t => (hi t y).aestronglyMeasurable) (hi x y)
      (integrable_active hn ha hb).aestronglyMeasurable
      (Eventually.of_forall fun z =>
        (J_cap_lip_left hn (Xminus n i z) (b n w i y z)).lipschitzOnWith)
      (integrable_const _) (hr.mono fun _ h => section_dx hn h.1 h.2.1)).2
  have dy : HasDerivAt (G n w i x)
      ((∫ z, active (n i) (b n w i y z) (a n i x z) ∂law n) / w i) y := by
    rw [funext (G_eq hn hw x), ← integral_div]
    exact (hasDerivAt_integral_of_dominated_loc_of_lip
      (F := f x) (bound := fun _ => qBound (n i) / w i) (x₀ := y)
      univ_mem (Eventually.of_forall fun t => (hi x t).aestronglyMeasurable) (hi x y)
      ((integrable_active hn hb ha).div_const (w i)).aestronglyMeasurable
      (Eventually.of_forall fun z =>
        (J_cap_lip_right hn hw (a n i x z) (Yminus n w i z)).lipschitzOnWith)
      (integrable_const _) (hr.mono fun _ h => section_dy hn h.1 h.2.2)).2
  exact ⟨dx.differentiableAt.hasDerivAt, dy.differentiableAt.hasDerivAt, dx, dy⟩

/-- With at least two distinct blocks, even points on the eigenvalue rays are regular. -/
theorem partials [Nontrivial ι] (hn : ∀ j, 0 < n j) (hw : ∀ j, 0 < w j)
    (hinj : Function.Injective w) (i : ι) (x y : ℝ) : Partials n w i x y :=
  partials_of_regular (hn i) (hw i) (regular_ae hn hw hinj i x y)

/-- In one block, exclude the kink where both thresholds bind. -/
theorem one_partials [Subsingleton ι] (hn : 0 < n i) (hw : 0 < w i)
    (hx : 0 < x) (hy : 0 < y) (hne : y ≠ w i * x) : Partials n w i x y :=
  partials_of_regular hn hw (one_regular_ae (n := n) (w := w) (i := i) hw hx hy hne)

end Rerandomization.Gaussian.Joint
