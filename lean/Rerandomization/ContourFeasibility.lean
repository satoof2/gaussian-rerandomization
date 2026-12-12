module

import all Rerandomization.MomentAlgebra
public import Rerandomization.ContourQuantile
public import Rerandomization.JointVariance
public import Rerandomization.AllGaussianMain
public import Rerandomization.ContourCalculus

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace Rerandomization.Gaussian.Joint

variable {ι : Type} [Fintype ι] [Nonempty ι] {n : ι → ℕ} {w : ι → ℝ} {p x y z : ℝ}
  (hn : ∀ i, 0 < n i) (hw : ∀ i, 0 < w i) (hp : p ∈ Ioo (0:ℝ) 1)

local notation "D" => model hn hw hp

def eventAt (z : ℝ) := A n w (xAt hn hw hp z) (yAt hn hw hp z)

def LAt := Contour.loss w (fun i => Function.uncurry (G n w i)) p (xAt hn hw hp)

def VAt (z : ℝ) := V p (eventAt hn hw hp z)

theorem measurable_eventAt (z : ℝ) : MeasurableSet (eventAt hn hw hp z) :=
  measurable_A _ _ _ _

theorem mass_eventAt (hz : 0 < z) : (law n).real (eventAt hn hw hp z) = p :=
  F_xAt hn hw hp hz

theorem LAt_eq (hz : 0 < z) :
    LAt hn hw hp z = (D).loss (eventAt hn hw hp z) := by
  have h := loss_eq (w := w) hn (xAt_pos hn hw hp hz) (yAt_pos hn hw hp hz)
  unfold v yAt at h
  rw [F_xAt hn hw hp hz] at h
  unfold LAt
  rw [Contour.loss_eq hn hp.1]
  exact h.symm

theorem VAt_eq (hz : 0 < z) :
    VAt hn hw hp z = maxVarianceRatio (varianceRatio n p
      (fun i => G n w i (xAt hn hw hp z) (yAt hn hw hp z))) := by
  have h := (recovery (w := w) hn (xAt_pos hn hw hp hz) (yAt_pos hn hw hp hz)).worst
  unfold v yAt at h
  rw [F_xAt hn hw hp hz] at h
  exact h

theorem ratio_pos_of_mem (hz : z ∈ Icc (D).a (D).b) : 0 < z :=
  ((D).geom.pos (D).lo).trans_le hz.1

theorem eventAt_right : eventAt hn hw hp (D).b = (D).B (D).b :=
  A_right hn hw hp ((D).geom.pos (D).hi) le_rfl

theorem eventAt_left : eventAt hn hw hp (D).a = (D).B (D).a :=
  A_left hn hw hp ((D).geom.pos (D).lo) le_rfl

theorem representative_values (hx : 0 < x) (hy : 0 < y) (he : F n w x y = p) :
    ∃ z ∈ Icc (D).a (D).b, A n w x y = eventAt hn hw hp z ∧
      (D).loss (A n w x y) = LAt hn hw hp z ∧ V p (A n w x y) = VAt hn hw hp z := by
  obtain ⟨r, hr, ha⟩ := representative hn hw hp hx hy he
  refine ⟨r, hr, ha, ?_⟩
  rw [ha, LAt_eq hn hw hp (ratio_pos_of_mem hn hw hp hr)]
  exact ⟨rfl, rfl⟩

theorem VAt_right : VAt hn hw hp (D).b = (D).mp := by
  rw [VAt, eventAt_right]
  exact ball_variance hn hw hp

theorem VAt_left : VAt hn hw hp (D).a = (D).M (D).a := by
  rw [VAt, eventAt_left]
  exact (D).variance _

theorem mp_le_VAt (hz : 0 < z) : (D).mp ≤ VAt hn hw hp z :=
  mp_le_V hn hw hp (measurable_eventAt hn hw hp z) (mass_eventAt hn hw hp hz)

theorem feasible_iff (τ : ℝ) :
    (Contour.feasible (D).a (D).b τ (VAt hn hw hp)).Nonempty ↔ (D).mp ≤ τ := by
  constructor
  · rintro ⟨r, hr, hv⟩
    exact (mp_le_VAt hn hw hp (ratio_pos_of_mem hn hw hp hr)).trans hv
  · intro h
    exact ⟨(D).b, right_mem_Icc.mpr ((D).lower (D).hi), (VAt_right hn hw hp).trans_le h⟩

theorem feasible_eventAt {τ : ℝ} (hz : z ∈ Contour.feasible (D).a (D).b τ (VAt hn hw hp)) :
    AllFeasible p τ (eventAt hn hw hp z) :=
  ⟨measurable_eventAt hn hw hp z, mass_eventAt hn hw hp (ratio_pos_of_mem hn hw hp hz.1), hz.2⟩

theorem continuousOn_xAt_Icc : ContinuousOn (xAt hn hw hp) (Icc (D).a (D).b) :=
  (continuousOn_xAt hn hw hp).mono fun _ hz => ratio_pos_of_mem hn hw hp hz

/-- Parametrizing by log slope keeps every moving quantile in the positive quadrant. -/
theorem continuous_G_exp (i : ι) :
    Continuous fun u => G n w i (xAt hn hw hp (Real.exp u)) (yAt hn hw hp (Real.exp u)) := by
  have h := Calibration.continuous_truncated (Q := fun u => rayScore n w (Real.exp u))
    (fun _ => (continuous_rayScore _ _ _).measurable)
    (fun _ => continuous_const.max (continuous_const.div Real.continuous_exp
      (fun u => (Real.exp_pos u).ne')))
    (continuous_xAt_exp hn hw hp) (fun u => ray_null hn hw (Real.exp_pos u) _)
    (integrable_block (n := n) i)
  simp_rw [ray_event n w (Real.exp_pos _), integral_indicator (measurable_A _ _ _ _)] at h
  exact h

private theorem from_exp {f : ℝ → ℝ} (hf : Continuous fun u => f (Real.exp u)) :
    ContinuousOn f (Icc (D).a (D).b) := by
  have h := hf.comp_continuousOn (Real.continuousOn_log.mono
    (show Icc (D).a (D).b ⊆ {0}ᶜ from fun _ hz => (ratio_pos_of_mem hn hw hp hz).ne'))
  exact h.congr fun z hz => by simp [Real.exp_log (ratio_pos_of_mem hn hw hp hz)]

theorem continuousOn_LAt : ContinuousOn (LAt hn hw hp) (Icc (D).a (D).b) := by
  apply from_exp hn hw hp
  exact (continuous_finsetSum _ fun i _ =>
    continuous_const.mul (continuous_G_exp hn hw hp i)).div_const _

theorem continuousOn_VAt : ContinuousOn (VAt hn hw hp) (Icc (D).a (D).b) := by
  apply from_exp hn hw hp
  simp_rw [VAt_eq hn hw hp (Real.exp_pos _)]
  apply Calibration.continuous_max
  intro i
  unfold varianceRatio
  exact (continuous_G_exp hn hw hp i).div_const _

end Rerandomization.Gaussian.Joint
