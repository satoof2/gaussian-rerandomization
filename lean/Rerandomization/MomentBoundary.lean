module

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section

open MeasureTheory Real Filter Set Topology
noncomputable section

namespace Rerandomization

/-- B is the mean endpoint contribution. -/
theorem moment_boundary_of_parts {m : ℕ} {F G B T S lam : ℝ}
    (avg : G = (m : ℝ) * F - 2 * B) (split : B = T + lam * S) :
    G = (m : ℝ) * F - 2 * (T + lam * S) := by
  rw [avg, split]

namespace MomentBoundary

-- Adapted from HGM.ChiSq (IntegrationByParts.lean), with the same rate 1/2.
variable {m : ℕ}

def density (m : ℕ) := ProbabilityTheory.gammaPDFReal (m / 2) (1 / 2)

private def coeff (m : ℕ) : ℝ := (1 / 2 : ℝ) ^ ((m : ℝ) / 2) / Gamma (m / 2)

private lemma weighted {r : ℝ} (hr : 0 < r) :
    r * density m r = coeff m * (r ^ ((m : ℝ) / 2) * exp (-(1/2) * r)) := by
  unfold density ProbabilityTheory.gammaPDFReal coeff
  rw [ite_eq_left hr.le, rpow_sub_one hr.ne', neg_mul]
  rw [← mul_assoc r, mul_left_comm r, mul_div_cancel₀ _ hr.ne', mul_assoc]

theorem hasDerivAt_twice_weighted {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x => 2 * (x * density m x)) ((m - r) * density m r) r := by
  have h := (((Real.hasDerivAt_rpow_const (p := (m : ℝ)/2) (Or.inl hr.ne')).mul
    ((hasDerivAt_id' r).const_mul (-(1/2))).exp).const_mul (coeff m)).const_mul 2
  refine HasDerivAt.congr_of_eventuallyEq ?_ (show (fun x => 2 * (x * density m x)) =ᶠ[𝓝 r]
    (fun x => 2 * (coeff m * (x ^ ((m : ℝ)/2) * exp (-(1/2) * x)))) from
      (lt_mem_nhds hr).mono fun x hx => congrArg (2 * ·) (weighted hx))
  convert h using 1
  unfold density ProbabilityTheory.gammaPDFReal coeff
  rw [ite_eq_left hr.le, rpow_sub_one hr.ne', neg_mul]
  field_simp
  ring

private lemma kernel {s : ℝ} (hs : -1 < s) :
    IntegrableOn (fun x : ℝ => coeff m * (x ^ s * exp (-(1/2) * x))) (Ioi 0) := by
  simpa only [rpow_one] using!
    (integrableOn_rpow_mul_exp_neg_mul_rpow hs (show (0:ℝ) < 1 by norm_num)
      (show (0:ℝ) < 1/2 by norm_num)).const_mul (coeff m)

theorem integrable_density (hm : 1 ≤ m) : IntegrableOn (density m) (Ioi 0) := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  refine (kernel (m := m) (s := (m:ℝ)/2 - 1) (by linarith)).congr_fun ?_ measurableSet_Ioi
  intro x hx
  simp only [density, ProbabilityTheory.gammaPDFReal, ite_eq_left ((mem_Ioi.mp hx).le), coeff, neg_mul,
    mul_assoc]

theorem integrable_weighted (m : ℕ) :
    IntegrableOn (fun x => x * density m x) (Ioi 0) := by
  refine (kernel (m := m) (s := (m:ℝ)/2) (by linarith [Nat.cast_nonneg (α := ℝ) m])).congr_fun ?_ measurableSet_Ioi
  exact fun _ hx => (weighted hx).symm

def q (m : ℕ) (r : ℝ) := r * density m r
def C (m : ℕ) (h : ℝ) := ∫ r in (0:ℝ)..h, density m r
def J (m : ℕ) (h : ℝ) := ∫ r in (0:ℝ)..h, q m r

@[simp] theorem q_zero (m : ℕ) : q m 0 = 0 := by simp [q]

theorem lower_limit (hm : 1 ≤ m) : Tendsto (q m) (𝓝[>] 0) (𝓝 0) := by
  have hp : 0 < (m:ℝ)/2 := by positivity
  have hc := (Real.continuous_rpow_const hp.le).mul
    ((continuous_const (y := -(1/2 : ℝ))).mul continuous_id').rexp
  apply Tendsto.congr' (f₁ := fun x : ℝ => coeff m * (x ^ ((m:ℝ)/2) * exp (-(1/2)*x)))
    (eventually_mem_nhdsWithin.mono fun _ hx => (weighted hx).symm)
  simpa [ContinuousWithinAt, zero_rpow hp.ne'] using!
    ((continuous_const (y := coeff m)).mul hc).continuousWithinAt (x := 0) (s := Ioi 0)

theorem truncated (hm : 1 ≤ m) {h : ℝ} (hh : 0 ≤ h) :
    J m h = (m : ℝ) * C m h - 2 * q m h := by
  rcases hh.eq_or_lt with rfl | hp
  · simp [J, C]
  have hi : IntervalIntegrable (density m) volume 0 h :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hp.le).2
      ((integrable_density hm).mono_set Ioc_subset_Ioi_self)
  have hj : IntervalIntegrable (q m) volume 0 h :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hp.le).2
      ((integrable_weighted m).mono_set Ioc_subset_Ioi_self)
  have hd (r : ℝ) (hr : 0 < r) :
      HasDerivAt (fun x => 2 * q m x) ((m:ℝ) * density m r - q m r) r := by
    simpa only [sub_mul, q] using hasDerivAt_twice_weighted (m := m) hr
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hp
    (fun r hr => hd r hr.1) ((hi.const_mul (m:ℝ)).sub hj)
    ((lower_limit hm).const_mul 2) (hd h hp).continuousAt.continuousWithinAt
  rw [intervalIntegral.integral_sub (hi.const_mul _) hj, intervalIntegral.integral_const_mul,
    mul_zero, sub_zero] at H
  unfold J C
  dsimp only at H
  rw [← H, sub_sub_cancel]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem average (hm : 1 ≤ m) {h : Ω → ℝ} (hh : ∀ w, 0 ≤ h w)
    (hc : Integrable (fun w => C m (h w)) μ) (hq : Integrable (fun w => q m (h w)) μ) :
    (∫ w, J m (h w) ∂μ) = (m : ℝ) * (∫ w, C m (h w) ∂μ) - 2 * ∫ w, q m (h w) ∂μ := by
  simp_rw [fun w => truncated hm (hh w)]
  rw [integral_sub (hc.const_mul _) (hq.const_mul _), integral_const_mul, integral_const_mul]

/-- For block i, a = x - X₋ᵢ and b = (y - Y₋ᵢ) / λᵢ. -/
def cap (a b : ℝ) := max 0 (min a b)
def active (m : ℕ) (a b : ℝ) := if 0 < a ∧ a < b then q m a else 0

theorem split_cap (m : ℕ) {a b : ℝ} (hne : a ≠ b) :
    q m (cap a b) = active m a b + active m b a := by
  rcases lt_or_gt_of_ne hne with hab | hba
  · rw [cap, min_eq_left hab.le]
    by_cases ha : 0 < a
    · simp [active, ha, hab, not_lt.mpr hab.le, max_eq_right ha.le]
    · simp [active, ha, not_lt.mpr hab.le, max_eq_left (le_of_not_gt ha)]
  · rw [cap, min_eq_right hba.le]
    by_cases hb : 0 < b
    · simp [active, hb, hba, not_lt.mpr hba.le, max_eq_right hb.le]
    · simp [active, hb, not_lt.mpr hba.le, max_eq_left (le_of_not_gt hb)]

/-- The two partial derivative formulas are separate analytic inputs. The
positive tie in the one-block case is excluded by the a.e. condition. -/
theorem split_average {a b : Ω → ℝ} {lam T S : ℝ} (hl : 0 < lam)
    (hne : ∀ᵐ w ∂μ, a w ≠ b w)
    (hx : Integrable (fun w => active m (a w) (b w)) μ)
    (hy : Integrable (fun w => active m (b w) (a w)) μ)
    (ht : T = ∫ w, active m (a w) (b w) ∂μ)
    (hs : S = (∫ w, active m (b w) (a w) ∂μ) / lam) :
    (∫ w, q m (cap (a w) (b w)) ∂μ) = T + lam * S := by
  rw [ht, hs, mul_div_cancel₀ _ hl.ne', ← integral_add hx hy]
  exact integral_congr_ae (hne.mono fun _ hw => split_cap m hw)

/-- Conditional representations and differentiation under the integral
are assumptions. Neither the averaged IBP nor the endpoint split is assumed. -/
theorem identity {a b : Ω → ℝ} {lam x y F T S : ℝ} {G : ℝ → ℝ → ℝ}
    (hm : 1 ≤ m) (hl : 0 < lam) (hne : ∀ᵐ w ∂μ, a w ≠ b w)
    (hc : Integrable (fun w => C m (cap (a w) (b w))) μ)
    (hx : Integrable (fun w => active m (a w) (b w)) μ)
    (hy : Integrable (fun w => active m (b w) (a w)) μ)
    (hf : F = ∫ w, C m (cap (a w) (b w)) ∂μ)
    (hg : G x y = ∫ w, J m (cap (a w) (b w)) ∂μ)
    (gx : HasDerivAt (fun t => G t y) T x) (gy : HasDerivAt (G x) S y)
    (dx : HasDerivAt (fun t => G t y) (∫ w, active m (a w) (b w) ∂μ) x)
    (dy : HasDerivAt (G x) ((∫ w, active m (b w) (a w) ∂μ) / lam) y) :
    G x y = (m : ℝ) * F - 2 * (T + lam * S) := by
  refine moment_boundary_of_parts ?_ (split_average hl hne hx hy (gx.unique dx) (gy.unique dy))
  rw [hf, hg]
  exact average hm (fun _ => le_max_left _ _) hc
    ((hx.add hy).congr (hne.mono fun _ hw => (split_cap m hw).symm))

end MomentBoundary
end Rerandomization
