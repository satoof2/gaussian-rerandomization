module

public import Rerandomization.Uniqueness
public import Rerandomization.BallMoment

@[expose] public section
open MeasureTheory Set Filter
noncomputable section

namespace Rerandomization
open Duality Calibration

variable {ι : Type} [Fintype ι] [Nonempty ι]
    {Ω : Type*} [MeasurableSpace Ω] [MetricSpace Ω] [Neg Ω]

/-- The comparison class always includes central symmetry. -/
def SymmetricMass (ν : Measure Ω) (p : ℝ) (A : Set Ω) : Prop :=
  MeasurableSet A ∧ ν.real A = p ∧ ∀ x, x ∈ A ↔ -x ∈ A

/-- Gaussian inputs and identifications needed by the theorem. -/
structure FloorModel (ι : Type) [Fintype ι] [Nonempty ι] (ν : Measure Ω) where
  n : ι → ℕ
  hn : ∀ i, 0 < n i
  lam : ι → ℝ
  lo : ι
  hi : ι
  lower : ∀ i, lam lo ≤ lam i
  upper : ∀ i, lam i ≤ lam hi
  p : ℝ
  small : p < 1
  R : ι → Ω → ℝ
  Y : Ω → ℝ
  geom : Geometry Y R lam
  even : ∀ i x, R i (-x) = R i x
  hr : ∀ i, Integrable (R i) ν
  B : ℝ → Set Ω
  t : ℝ → ℝ
  v : ℝ → ι → ℝ
  ht : ∀ c, 0 < t c
  cand : ∀ c, Candidate ν Y R lam n p c (B c) (t c) (v c)
  null : ∀ c s, ∀ᵐ x ∂ν, score Y R (multiplier lam c) x ≠ s
  V : Set Ω → ℝ
  variance : ∀ c, V (B c) = maxVarianceRatio (v c)
  K : Set Ω → BlockCoord n → BlockCoord n → ℝ
  cap : ∀ A, SymmetricMass ν p A → CovarianceCap (K A) (V A)
  trace : ∀ A, SymmetricMass ν p A → ∀ i,
    mean ν p A (R i) = ∑ j : Fin (n i), K A ⟨i,j⟩ ⟨i,j⟩

namespace FloorModel
variable {ν : Measure Ω} (D : FloorModel ι ν) {A : Set Ω} {τ : ℝ}

def a := D.lam D.lo
def b := D.lam D.hi
def dim := ∑ i, D.n i
def X (x : Ω) := ∑ i, D.R i x
def q := D.t D.b / D.b
def M (c : ℝ) := maxVarianceRatio (D.v c)
def loss (A : Set Ω) := mean ν D.p A D.Y

theorem dim_pos : 0 < (D.dim : ℝ) := by
  exact Nat.cast_pos.mpr (Finset.sum_pos (fun i _ => D.hn i) Finset.univ_nonempty)

theorem ball_score (x : Ω) :
    score D.Y D.R (multiplier D.lam D.b) x = D.b * D.X x := by
  rw [D.geom.score_eq, X, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [max_eq_right (show D.lam i ≤ D.b from D.upper i)]

theorem ball_quantile : Quantile ν D.X (D.B D.b) D.q D.p := by
  have h := (D.cand D.b).quantile
  refine ⟨h.pos, h.measurable, h.mass, fun x => ?_⟩
  rw [h.level, D.ball_score, q, le_div_iff₀ (show 0 < D.b from D.geom.pos D.hi), mul_comm]

theorem ball_null : ∀ᵐ x ∂ν, D.X x ≠ D.q := by
  filter_upwards [(D.cand D.b).levelNull] with x hx
  intro he
  apply hx
  rw [D.ball_score, he, q, mul_div_cancel₀ _ (show 0 < D.b from D.geom.pos D.hi).ne']

theorem mean_X (A : Set Ω) :
    mean ν D.p A D.X = ∑ i, mean ν D.p A (D.R i) := by
  unfold mean X
  rw [integral_finsetSum _ (fun i _ => (D.hr i).integrableOn), Finset.sum_div]

theorem ball_trace : mean ν D.p (D.B D.b) D.X = D.dim * D.M D.b := by
  rw [D.mean_X, dim, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by
    rw [(D.cand D.b).moment, M, Ellipsoid.floor_max (D.cand D.b).order i (D.upper i)]

theorem trace_le (h : SymmetricMass ν D.p A) :
    mean ν D.p A D.X ≤ D.dim * D.V A := by
  rw [D.mean_X, dim, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => (D.cap A h).block (D.trace A h) i

variable [IsProbabilityMeasure ν]

theorem trace_minimum (h : SymmetricMass ν D.p A) :
    D.M D.b ≤ D.V A ∧ (D.V A ≤ D.M D.b → A =ᵐ[ν] D.B D.b) := by
  have hi : Integrable D.X ν := integrable_finsetSum _ fun i _ => D.hr i
  have he := D.ball_quantile.mean_sub h.1 h.2.1 hi
  have hmin : mean ν D.p (D.B D.b) D.X ≤ mean ν D.p A D.X := by
    rw [← sub_nonneg, he]
    exact div_nonneg (integral_nonneg gap_nonneg) D.ball_quantile.pos.le
  rw [D.ball_trace] at hmin he
  refine ⟨le_of_mul_le_mul_left (hmin.trans (D.trace_le h)) D.dim_pos, fun hv => ?_⟩
  apply ae_eq_of_gap_zero h.1 D.ball_quantile.measurable hi D.ball_null
  have eq := le_antisymm ((D.trace_le h).trans
    (mul_le_mul_of_nonneg_left hv D.dim_pos.le)) hmin
  rw [eq, sub_self, eq_div_iff D.ball_quantile.pos.ne', zero_mul] at he
  exact he.symm

def Feasible (τ : ℝ) (A : Set Ω) := SymmetricMass ν D.p A ∧ D.V A ≤ τ

/-- Optimality, dual attainment, and uniqueness modulo null sets. -/
def Optimal (τ c : ℝ) : Prop :=
  D.Feasible τ (D.B c) ∧
  D.loss (D.B c) = bound ν D.p (D.B c) (score D.Y D.R (multiplier D.lam c))
    D.n (multiplier D.lam c) τ ∧
  ∀ A, D.Feasible τ A → D.loss (D.B c) ≤ D.loss A ∧
    (D.loss A ≤ D.loss (D.B c) → A =ᵐ[ν] D.B c)

omit [IsProbabilityMeasure ν] in
theorem symmetric (c : ℝ) : SymmetricMass ν D.p (D.B c) := by
  have h := (D.cand c).quantile
  refine ⟨h.measurable, h.mass, fun x => ?_⟩
  simp only [h.level, D.geom.score_eq, D.even]

omit [IsProbabilityMeasure ν] in
theorem hy : Integrable D.Y ν := by
  rw [funext D.geom.objective]
  exact integrable_finsetSum _ fun i _ => (D.hr i).const_mul _

theorem feasible_iff (τ : ℝ) : (∃ A, D.Feasible τ A) ↔ D.M D.b ≤ τ := by
  constructor
  · rintro ⟨A, ha, hv⟩
    exact (D.trace_minimum ha).1.trans hv
  · intro h
    exact ⟨D.B D.b, D.symmetric _, by rw [D.variance]; exact h⟩

theorem optimal_of_slack {c : ℝ} (hv : D.M c ≤ τ)
    (hc : ∀ i, slack ν D.p (D.B c) D.R D.n (multiplier D.lam c) τ i = 0) :
    D.Optimal τ c := by
  have h := D.cand c
  have he := attain D.hy D.hr h.quantile hc
  refine ⟨⟨D.symmetric _, by rw [D.variance]; exact hv⟩, he, ?_⟩
  rintro A ⟨ha, hτ⟩
  have hf (i : ι) : mean ν D.p A (D.R i) ≤ (D.n i : ℝ) * τ :=
    ((D.cap A ha).block (D.trace A ha) i).trans
      (mul_le_mul_of_nonneg_left hτ (Nat.cast_nonneg _))
  exact ⟨he.le.trans (lower_bound D.hy D.hr h.quantile ha.1 ha.2.1
    (multiplier_nonneg D.lam c) hf),
    ae_eq_of_le_complementary D.hy D.hr h.quantile ha.1 ha.2.1
      (multiplier_nonneg D.lam c) hf h.levelNull hc⟩

theorem active (c : ℝ) : D.Optimal (D.M c) c :=
  D.optimal_of_slack le_rfl (D.cand c).complementary

omit [IsProbabilityMeasure ν] in
theorem euclidean_level (x : Ω) : x ∈ D.B D.a ↔ D.Y x ≤ D.t D.a := by
  have hz (i : ι) : multiplier D.lam D.a i = 0 :=
    max_eq_right (sub_nonpos.mpr (D.lower i))
  simp [(D.cand D.a).quantile.level, score, hz]

theorem euclidean (h : D.M D.a ≤ τ) : D.Optimal τ D.a := by
  apply D.optimal_of_slack h
  intro i
  have hz : multiplier D.lam D.a i = 0 := max_eq_right (sub_nonpos.mpr (D.lower i))
  rw [slack, hz, zero_mul]

open MomentBoundary

def mp := C (D.dim + 2) D.q / D.p

omit [IsProbabilityMeasure ν] in
theorem ball_value (hJ : (∫ x in D.B D.b, D.X x ∂ν) = J D.dim D.q) :
    D.M D.b = D.mp := by
  have hq : 0 < D.q := div_pos (D.ht D.b) (D.geom.pos D.hi)
  apply mul_left_cancel₀ D.dim_pos.ne'
  rw [← D.ball_trace, mean, hJ, ballMoment D.dim (Nat.cast_pos.mp D.dim_pos) D.q hq.le,
    mul_div_assoc, mp]

/-- The two radial integrals for X under the Gaussian law. -/
structure RadialLaw : Prop where
  mass : ∀ r ≥ 0, ν.real {x | D.X x ≤ r} = C D.dim r
  moment : ∀ r ≥ 0, (∫ x in {x | D.X x ≤ r}, D.X x ∂ν) = J D.dim r

omit [IsProbabilityMeasure ν] in
theorem radial (law : D.RadialLaw) : C D.dim D.q = D.p ∧ D.M D.b = D.mp := by
  have hq : 0 ≤ D.q := (div_pos (D.ht D.b) (D.geom.pos D.hi)).le
  have hb : {x | D.X x ≤ D.q} = D.B D.b :=
    Set.ext fun x => (D.ball_quantile.level x).symm
  constructor
  · rw [← law.mass D.q hq, hb, D.ball_quantile.mass]
  · apply D.ball_value
    rw [← hb, law.moment D.q hq]

/-- All cases use the original objective Y, including when the floor is active. -/
structure MainResult : Prop where
  quantile : C D.dim D.q = D.p
  endpoints : D.M D.b = D.mp ∧ D.mp ≤ D.M D.a
  minimum : ∀ A, SymmetricMass ν D.p A → D.mp ≤ D.V A
  feasible : ∀ τ, (∃ A, D.Feasible τ A) ↔ D.mp ≤ τ
  impossible : ∀ τ < D.mp, ¬ ∃ A, D.Feasible τ A
  ball : D.Optimal D.mp D.b ∧ ∀ A, D.Feasible D.mp A → A =ᵐ[ν] D.B D.b
  interior : ∀ τ ∈ Ioo D.mp (D.M D.a), ∃ c ∈ Ioo D.a D.b,
    D.M c = τ ∧ D.Optimal τ c ∧ ∀ d ∈ Icc D.a D.b, D.M d = τ → d = c
  inactive : ∀ τ, D.M D.a ≤ τ → D.Optimal τ D.a
  isotropic : D.a = D.b → D.M D.a = D.mp ∧ D.B D.a = D.B D.b
  decreasing : D.a < D.b → StrictAntiOn D.M (Icc D.a D.b)
  optimum : ∀ τ, D.mp ≤ τ → ∃ c ∈ Icc D.a D.b, D.Optimal τ c

variable [OpensMeasurableSpace Ω] [ν.IsOpenPosMeasure]

theorem main_theorem (law : D.RadialLaw) : D.MainResult := by
  obtain ⟨hC, hb⟩ := D.radial law
  have hab : D.a ≤ D.b := D.lower D.hi
  have hend : D.M D.b ≤ D.M D.a := by
    have h := (D.trace_minimum (D.symmetric D.a)).1
    rw [D.variance] at h
    exact h
  have hc : Continuous D.M :=
    continuous_family D.geom D.hr D.hn D.cand D.ht D.null
  have hs : D.a < D.b → StrictAntiOn D.M (Icc D.a D.b) :=
    fun h => strictAnti_floor (lo := D.lo) (hi := D.hi)
      D.geom D.hy D.hr D.hn D.cand D.ht D.null h hend
  have hf (τ : ℝ) : (∃ A, D.Feasible τ A) ↔ D.mp ≤ τ := by
    rw [D.feasible_iff, hb]
  refine ⟨hC, ⟨hb, hb.symm.trans_le hend⟩, fun A ha =>
    hb.symm.trans_le (D.trace_minimum ha).1, hf,
    fun τ hτ h => (not_le.mpr hτ) ((hf τ).mp h), ?_, ?_,
    fun _ => D.euclidean, ?_, hs, ?_⟩
  · rw [← hb]
    exact ⟨D.active _, fun A ha => (D.trace_minimum ha.1).2 ha.2⟩
  · intro τ hτ
    have ht : τ ∈ Ioo (D.M D.b) (D.M D.a) := ⟨hb.trans_lt hτ.1, hτ.2⟩
    have hlt : D.a < D.b := hab.lt_of_ne fun he =>
      (ne_of_lt (ht.1.trans ht.2)) (congrArg D.M he.symm)
    obtain ⟨c, hcm, he⟩ := exists_interior hlt hc.continuousOn ht
    exact ⟨c, hcm, he, he ▸ D.active c, fun d hd hdτ =>
      (hs hlt).injOn hd (Ioo_subset_Icc_self hcm) (hdτ.trans he.symm)⟩
  · intro he
    rw [he]
    exact ⟨hb, rfl⟩
  · intro τ hτ
    rcases le_total (D.M D.a) τ with ha | ha
    · exact ⟨D.a, left_mem_Icc.mpr hab, D.euclidean ha⟩
    obtain ⟨c, hcm, he⟩ := exists_floor hab hc.continuousOn
      (show τ ∈ Icc (D.M D.b) (D.M D.a) from ⟨hb.trans_le hτ, ha⟩)
    exact ⟨c, hcm, he ▸ D.active c⟩

end FloorModel
end Rerandomization
