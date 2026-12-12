module

public import Rerandomization.JointRegularity
public import Rerandomization.GaussianModel
public import Rerandomization.Moments
import all Rerandomization.MomentCovariance
import all Rerandomization.MomentAlgebra

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace Rerandomization.Gaussian.Joint
open Duality Ellipsoid MomentBoundary

variable {ι : Type} [Fintype ι] {n : ι → ℕ} {w : ι → ℝ} {x y : ℝ}

def v (n : ι → ℕ) (w : ι → ℝ) (x y : ℝ) :=
  varianceRatio n (F n w x y) (fun i => G n w i x y)

structure Boundary (n : ι → ℕ) (w : ι → ℝ) (x y : ℝ) (i : ι) : Prop where
  moment : G n w i x y = n i * F n w x y - 2 * (T n w i x y + w i * S n w i x y)
  ratio : v n w x y i = 1 - 2 * (T n w i x y + w i * S n w i x y) / (n i * F n w x y)

variable (hn : ∀ i, 0 < n i) (hw : ∀ i, 0 < w i) (hx : 0 < x) (hy : 0 < y)

section
variable [DecidableEq ι]
include hn hw hx hy

private theorem boundary_of_partials (i : ι)
    (he : ∀ᵐ z ∂law n, a n i x z ≠ b n w i y z) (h : Partials n w i x y) :
    Boundary n w x y i := by
  have ha := (continuous_a n i x).measurable
  have hb := (continuous_b n w i y).measurable
  have hc := integrable_C_cap (μ := law n) (hn i) ha hb
  have ht := integrable_active (μ := law n) (hn i) ha hb
  have hs := integrable_active (μ := law n) (hn i) hb ha
  have hf := F_eq (hn i) (hw i) x y
  have hg := G_eq (hn i) (hw i) x y
  exact ⟨MomentBoundary.identity (G := G n w i) (hn i) (hw i) he hc ht hs hf hg
    h.gx h.gy h.dx h.dy, varianceRatio_of_integrals (G := G n w)
      (T := fun j => T n w j x y) (S := fun j => S n w j x y) (lam := w)
      hn (F_pos n w hx hy) i (hw i) he hc ht hs hf hg h.gx h.gy h.dx h.dy⟩

theorem boundary [Nontrivial ι] (hinj : Function.Injective w) (i : ι) :
    Boundary n w x y i :=
  boundary_of_partials hn hw hx hy i (switch_null hn hw hinj i x y) (partials hn hw hinj i x y)

theorem one_boundary [Subsingleton ι] (i : ι) (hne : y ≠ w i * x) :
    Boundary n w x y i :=
  boundary_of_partials hn hw hx hy i
    ((one_regular_ae (n := n) (w := w) (i := i) (hw i) hx hy hne).mono fun _ h => h.1)
    (one_partials (hn i) (hw i) hx hy hne)

end

variable (n w x y)

theorem symmetric : SymmetricMass (law n) (F n w x y) (A n w x y) := by
  refine ⟨measurable_A _ _ _ _, rfl, fun z => ?_⟩
  simp [A, X, form, even]

theorem zero_mean : coordMean (F n w x y) (A n w x y) = 0 := by
  have h := symmetric n w x y
  exact funext (centered h.1 h.2.2 _)

def raw (j k : BlockCoord n) :=
  mean (law n) (F n w x y) (A n w x y) fun z => z j * z k

private theorem mem_forms (z : BlockCoord n → ℝ) :
    z ∈ A n w x y ↔ Q (fun _ => 1) z ≤ x ∧ Q (fun j => w j.1) z ≤ y := by
  simp [A, X, sum_block, form_eq, Q]

private theorem flip_raw (c j k : BlockCoord n) :
    flipSign c j * flipSign c k * raw n w x y j k = raw n w x y j k := by
  let s := flipSign c
  have hs : ∀ l, s l = 1 ∨ s l = -1 := by intro l; simp [s, flipSign]; tauto
  have hs2 : ∀ l, s l ^ 2 = 1 := by intro l; simp [s, flipSign, ite_pow]
  let f := (A n w x y).indicator (fun z => z j * z k)
  have hf : Measurable f :=
    ((measurable_pi_apply j).mul (measurable_pi_apply k)).indicator (measurable_A _ _ _ _)
  have mp := signs s hs
  unfold raw mean
  rw [← integral_indicator (measurable_A n w x y), ← mul_div_assoc]
  congr 1
  change s j * s k * (∫ z, f z ∂law n) = _
  calc
    _ = ∫ z, f (fun l => s l * z l) ∂law n := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      simp only [f, indicator, mem_forms, sign_eq _ z s hs2]
      split <;> ring
    _ = _ := by rw [← integral_map mp.measurable.aemeasurable hf.aestronglyMeasurable, mp.map_eq]

theorem symmetry :
    MomentSymmetry (coordMean (F n w x y) (A n w x y)) (raw n w x y) := by
  rw [zero_mean]
  refine ⟨by simp, flip_raw n w x y, by simp, ?_⟩
  intro i j k u t
  let c : BlockCoord n := ⟨i,j⟩
  let d : BlockCoord n := ⟨i,k⟩
  have he (z : BlockCoord n → ℝ) (l : ι → ℝ) :
      Q (fun a => l a.1) (swap c d z) = Q (fun a => l a.1) z := by
    apply sub_eq_zero.mp
    rw [swap_diff]
    simp [c,d]
  have hm (z : BlockCoord n → ℝ) : swap c d z ∈ A n w x y ↔ z ∈ A n w x y := by
    rw [mem_forms, mem_forms, he z (fun _ => 1), he z w]
  dsimp only
  unfold raw mean
  rw [← integral_indicator (measurable_A n w x y), ← integral_indicator (measurable_A n w x y)]
  congr 1
  exact (show _ = ∫ z, (A n w x y).indicator (fun r => r u * r t) (swap c d z) ∂law n by
    apply integral_congr_ae
    filter_upwards with z
    simp only [indicator, hm, swap, c, d]; congr!).trans (swap_integral standard c d _)

theorem raw_trace (i : ι) :
    ∑ j : Fin (n i), raw n w x y ⟨i,j⟩ ⟨i,j⟩ = G n w i x y / F n w x y := by
  have h := covariance_trace (symmetric n w x y) i
  simp only [covariance, zero_mean, Pi.zero_apply, zero_mul, sub_zero] at h
  exact h.symm

variable {n w x y}
include hn hx hy

theorem cov_eq (j k : BlockCoord n) :
    covariance (F n w x y) (A n w x y) j k = if j = k then v n w x y j.1 else 0 :=
  (symmetry n w x y).covariance_eq hn (F_pos n w hx hy) (raw_trace n w x y) j k

theorem loss_eq :
    mean (law n) (F n w x y) (A n w x y) (form n w) = momentLoss n w (v n w x y) := by
  rw [v, momentLoss_eq_sum_div _ _ hn (F_pos n w hx hy)]
  unfold mean form G
  rw [integral_finsetSum _ (fun i _ => ((integrable_block i).const_mul (w i)).integrableOn)]
  simp only [integral_const_mul]

theorem variance_eq [Nonempty ι] :
    V (F n w x y) (A n w x y) = maxVarianceRatio (v n w x y) := by
  obtain ⟨i, hi, _⟩ := weightedRatio_attained (v n w x y) (show (0 : ℝ) < 1 by norm_num)
  let c : BlockCoord n := ⟨i, 0, hn i⟩
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨fun j => if j = c then 1 else 0, by simp [ite_pow], ?_⟩
    simpa [ite_mul, mul_ite, cov_eq hn hx hy, c] using hi
  · rintro _ ⟨z, hz, rfl⟩
    rw [Fintype.sum_sigma] at hz
    have h := weightedRatio_le_max (v n w x y) (fun j => ∑ k : Fin (n j), z ⟨j,k⟩ ^ 2)
      (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by rw [hz]; exact one_pos)
    rw [hz, div_one] at h
    simp only [cov_eq hn hx hy, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Fintype.sum_sigma]
    simpa only [Finset.sum_mul, Finset.mul_sum, pow_two, mul_comm, mul_left_comm, mul_assoc] using h

include hw in
theorem isotropic [Subsingleton ι] (i : ι) :
    let t := min x (y / w i)
    v n w x y i = C (n i + 2) t / C (n i) t := by
  let t := min x (y / w i)
  have ht : 0 ≤ t := le_min hx.le (div_pos hy (hw i)).le
  let : Unique ι := ⟨⟨i⟩, fun j => Subsingleton.elim j i⟩
  have he : A n w x y = {z | ∑ j, block n j z ≤ t} := by
    ext z
    simp only [A, X, form, mem_ofPred_eq, Fintype.sum_unique, t, le_min_iff,
      le_div_iff₀ (hw i), show (default : ι) = i from rfl, mul_comm (w i)]
  have hf : F n w x y = C (n i) t := by
    unfold F
    rw [he, radial_mass hn t ht, Fintype.sum_unique]
    rfl
  have hg : G n w i x y = (n i : ℝ) * C (n i + 2) t := by
    unfold G
    rw [he]
    simpa only [Fintype.sum_unique, show (default : ι) = i from rfl] using radial_shift hn t ht
  change G n w i x y / ((n i : ℝ) * F n w x y) = _
  rw [hf, hg, mul_div_mul_left _ _ (show (n i : ℝ) ≠ 0 by exact_mod_cast (hn i).ne')]

structure Recovery [Nonempty ι] (n : ι → ℕ) (w : ι → ℝ) (x y : ℝ) : Prop where
  mass : 0 < F n w x y
  centered : coordMean (F n w x y) (A n w x y) = 0
  normalize : ∀ i, v n w x y i = G n w i x y / (n i * F n w x y)
  entries : ∀ j k, covariance (F n w x y) (A n w x y) j k =
    if j = k then v n w x y j.1 else 0
  worst : V (F n w x y) (A n w x y) = maxVarianceRatio (v n w x y)
  loss : mean (law n) (F n w x y) (A n w x y) (form n w) =
    ∑ i, (n i : ℝ) * w i * v n w x y i

theorem recovery [Nonempty ι] : Recovery n w x y :=
  ⟨F_pos n w hx hy, zero_mean _ _ _ _, fun _ => rfl, cov_eq hn hx hy,
    variance_eq hn hx hy, loss_eq hn hx hy⟩

variable [DecidableEq ι]
include hw

/-- The positive quadrant includes the rays through the eigenvalues. -/
theorem joint_variance [Nontrivial ι] (hinj : Function.Injective w) :
    Recovery n w x y ∧ (∀ i, Boundary n w x y i) ∧ RegularOn n w (Ioi 0 ×ˢ Ioi 0) :=
  ⟨recovery hn hx hy, boundary hn hw hx hy hinj, quadrant_partials hn hw hinj⟩

/-- At the kink the distribution function ratio still determines the covariance. -/
theorem one_variance [Nonempty ι] [Subsingleton ι] (i : ι) :
    Recovery n w x y ∧
    (let t := min x (y / w i)
     v n w x y i = C (n i + 2) t / C (n i) t) ∧
    (y ≠ w i * x → Boundary n w x y i) ∧
    RegularOn n w {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.2 ≠ w i * p.1} :=
  ⟨recovery hn hx hy, isotropic hn hw hx hy i, one_boundary hn hw hx hy i,
    one_partials_on hn hw i⟩

end Rerandomization.Gaussian.Joint
