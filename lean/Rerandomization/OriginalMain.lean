module

public import Rerandomization.OriginalMoments
public import Rerandomization.AllGaussianMain

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Matrix Set

namespace Rerandomization.Gaussian
open Duality

variable {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} {p τ c : ℝ}
    {C : Set (EuclideanSpace ℝ (Fin d))}

def Original.Feasible (S : Matrix (Fin d) (Fin d) ℝ) (p τ : ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  MeasurableSet C ∧ (multivariateGaussian 0 S).real C = p ∧ Original.worst S p C ≤ τ

namespace SpectralMap
variable (B : SpectralMap S) (hS : S.PosDef) (hp : p ∈ Ioo (0:ℝ) 1)

scoped instance blocks (B : SpectralMap S) : Nonempty (Fin B.k) := ⟨⟨0, B.hk⟩⟩

abbrev family (hp : p ∈ Ioo (0:ℝ) 1) := model B.hn B.hw hp

def region (hp : p ∈ Ioo (0:ℝ) 1) (c : ℝ) :=
  B.T.symm ⁻¹' (B.family hp).B c

theorem event_region (c : ℝ) :
    B.event (B.region hp c) = (B.family hp).B c := by
  ext x
  simp [event, region]

theorem region_level (c : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    y ∈ B.region hp c ↔
      form B.n (fun i => max (B.w i) c) (B.T.symm y) ≤ (B.family hp).t c := Iff.rfl

theorem euclidean_region :
    let D := B.family hp
    B.region hp D.a = {y | ‖y‖ ^ 2 ≤ D.t D.a} := by
  let D := B.family hp
  ext y
  change B.T.symm y ∈ D.B D.a ↔ ‖y‖ ^ 2 ≤ D.t D.a
  rw [D.euclidean_level]
  change form B.n B.w (B.T.symm y) ≤ _ ↔ _
  rw [← B.norm_T_sq, B.T.apply_symm_apply]

include hS in
theorem mahalanobis_region :
    let D := B.family hp
    B.region hp D.b = {y | y.ofLp ⬝ᵥ (S⁻¹ *ᵥ y.ofLp) ≤ D.q} := by
  let D := B.family hp
  ext y
  change B.T.symm y ∈ D.B D.b ↔ _ ≤ D.q
  rw [D.ball_quantile.level]
  change (∑ i, block B.n i (B.T.symm y)) ≤ _ ↔ _
  rw [← B.mahalanobis_T hS, B.T.apply_symm_apply]

include hS in
theorem region_properties (c : ℝ) :
    MeasurableSet (B.region hp c) ∧
    (multivariateGaussian 0 S).real (B.region hp c) = p ∧
    Original.worst S p (B.region hp c) = (B.family hp).M c := by
  let D := B.family hp
  have h := (D.cand c).quantile
  have hm : (multivariateGaussian 0 S).real (B.region hp c) = p :=
    (mass_original B.T hS B.direction_sq (D.B c)).trans h.mass
  refine ⟨h.measurable.preimage B.T.symm.continuous.measurable, hm, ?_⟩
  rw [B.worst_eq hS hp.1 hm, B.event_region]
  exact D.variance c

include hS in
theorem event_ae_region (c : ℝ) :
    B.event C =ᵐ[law B.n] (B.family hp).B c ↔
      C =ᵐ[multivariateGaussian 0 S] B.region hp c := by
  rw [← B.event_region hp c]
  exact ae_preimage_iff B.T hS B.direction_sq C _

include hS hp in
theorem event_feasible (h : Original.Feasible S p τ C) :
    AllFeasible p τ (B.event C) :=
  ⟨h.1.preimage B.T.continuous.measurable,
    (mass_preimage B.T hS B.direction_sq C).trans h.2.1,
    (B.constraint_iff hS hp.1 h.2.1 τ).mp h.2.2⟩

/-- Calibration and feasibility, with all competing sets in the original space. -/
structure Regimes (hp : p ∈ Ioo (0:ℝ) 1) : Prop where
  continuous : Continuous (B.family hp).M
  endpoints : let D := B.family hp; D.M D.b = D.mp ∧ D.mp ≤ D.M D.a
  isotropic : B.k = 1 → let D := B.family hp; D.M D.a = D.mp ∧ B.region hp D.a = B.region hp D.b
  anisotropic : 2 ≤ B.k → let D := B.family hp; D.mp < D.M D.a ∧ StrictAntiOn D.M (Icc D.a D.b)
  euclidean : let D := B.family hp; B.region hp D.a = {y | ‖y‖ ^ 2 ≤ D.t D.a}
  mahalanobis : let D := B.family hp; B.region hp D.b = {y | y.ofLp ⬝ᵥ (S⁻¹ *ᵥ y.ofLp) ≤ D.q}
  family_mass : ∀ c, MeasurableSet (B.region hp c) ∧
    (multivariateGaussian 0 S).real (B.region hp c) = p ∧
    Original.worst S p (B.region hp c) = (B.family hp).M c
  feasible : ∀ t, (∃ C, Original.Feasible S p t C) ↔ (B.family hp).mp ≤ t
  bottom : ∀ C, MeasurableSet C → (multivariateGaussian 0 S).real C = p →
    (Original.worst S p C ≤ (B.family hp).mp ↔
      C =ᵐ[multivariateGaussian 0 S] B.region hp (B.family hp).b)

include hS in
theorem regimes : B.Regimes hp := by
  let D := B.family hp
  have r := all_regimes B.hn B.hw hp
  refine ⟨r.continuous, r.endpoints, ?_, ?_, B.euclidean_region hp,
    B.mahalanobis_region hS hp, B.region_properties hS hp, ?_, ?_⟩
  · intro hk
    have he : D.lo = D.hi := Fin.ext (by omega)
    have hab : D.a = D.b := congrArg D.lam he
    exact ⟨(r.isotropic hab).1, congrArg (B.region hp) hab⟩
  · intro hk
    exact distinct_weights B.hn B.hw hp
      (B.sorted (show (⟨0, B.hk⟩ : Fin B.k) < ⟨1, hk⟩ from Nat.zero_lt_one))
  · intro t
    constructor
    · rintro ⟨C, hc⟩
      exact (r.feasible t).mp ⟨_, B.event_feasible hS hp hc⟩
    · intro ht
      obtain ⟨z, hz⟩ := r.choice t ht
      obtain ⟨ha, hm, hv⟩ := B.region_properties hS hp z
      exact ⟨_, ha, hm, hv.trans_le ((D.variance z).symm.trans_le hz.optimal.1.2)⟩
  · intro C ha hm
    rw [B.constraint_iff hS hp.1 hm, ← B.event_ae_region hS hp]
    exact r.bottom _ (ha.preimage B.T.continuous.measurable)
      ((mass_preimage B.T hS B.direction_sq C).trans hm)

structure Minimum (hp : p ∈ Ioo (0:ℝ) 1) (τ c : ℝ) : Prop where
  choice : FloorChoice (B.family hp) τ c
  feasible : Original.Feasible S p τ (B.region hp c)
  active : τ ≤ (B.family hp).M (B.family hp).a → Original.worst S p (B.region hp c) = τ
  slack : (B.family hp).M (B.family hp).a < τ → Original.worst S p (B.region hp c) < τ
  value : Original.loss S p (B.region hp c) =
    ∑ i, B.w i * mean (law B.n) p ((B.family hp).B c) (block B.n i)
  loss : ∀ C, Original.Feasible S p τ C →
    Original.loss S p (B.region hp c) ≤ Original.loss S p C ∧
    (Original.loss S p C = Original.loss S p (B.region hp c) ↔
      C =ᵐ[multivariateGaussian 0 S] B.region hp c)

structure CenteredMinimum (hp : p ∈ Ioo (0:ℝ) 1) (τ c : ℝ) : Prop where
  minimum : B.Minimum hp τ c
  attained : (Original.K S p (B.region hp c)).trace = Original.loss S p (B.region hp c)
  trace : ∀ C, Original.Feasible S p τ C →
    Original.loss S p (B.region hp c) ≤ (Original.K S p C).trace ∧
    ((Original.K S p C).trace = Original.loss S p (B.region hp c) ↔
      C =ᵐ[multivariateGaussian 0 S] B.region hp c)
  strong : ∀ C, Original.Feasible S p τ C →
    Original.loss S p (B.region hp c) + ‖Original.mu S p C‖ ^ 2 ≤ Original.loss S p C ∧
    (Original.loss S p C = Original.loss S p (B.region hp c) + ‖Original.mu S p C‖ ^ 2 ↔
      C =ᵐ[multivariateGaussian 0 S] B.region hp c)

include hS in
theorem centered_minimum (hc : FloorChoice (B.family hp) τ c) :
    B.CenteredMinimum hp τ c := by
  let D := B.family hp
  have ho := all_optimum B.hn B.hw hp hc
  obtain ⟨ha, hm, hv⟩ := B.region_properties hS hp c
  have hval : Original.loss S p (B.region hp c) = D.loss (D.B c) := by
    rw [B.loss_eq hS, B.event_region]
    rfl
  refine ⟨⟨hc, ⟨ha, hm, hv.trans_le (ho.variance.symm.trans_le ho.feasible.2.2)⟩,
    fun ht => hv.trans (hc.active ht), fun ht => hv.trans_lt (hc.slack ht),
    hval.trans ho.value, ?_⟩, ?_, ?_, ?_⟩
  · intro C h
    rw [hval, B.loss_eq hS p C, ← B.event_ae_region hS hp]
    exact ho.loss _ (B.event_feasible hS hp h)
  · rw [B.trace_eq hS hp.1 hm, B.event_region, hval]
    exact ho.trace_value
  · intro C h
    rw [hval, B.trace_eq hS hp.1 h.2.1, ← B.event_ae_region hS hp]
    exact ho.trace _ (B.event_feasible hS hp h)
  · intro C h
    rw [hval, B.loss_eq hS p C, B.penalty_eq hS, ← B.event_ae_region hS hp]
    exact ho.strong _ (B.event_feasible hS hp h)

end SpectralMap
open scoped SpectralMap

variable [NeZero d] (hS : S.PosDef) (hp : p ∈ Ioo (0:ℝ) 1) (τ : ℝ)

/-- Theorem 1 for the original Gaussian, with the spectral data constructed from S. -/
theorem original_main_theorem :
    let B := SpectralMap.ofPosDef hS
    B.Regimes hp ∧ ((B.family hp).mp ≤ τ → ∃ c, B.Minimum hp τ c) := by
  let B := SpectralMap.ofPosDef hS
  refine ⟨B.regimes hS hp, fun ht => ?_⟩
  obtain ⟨c, hc⟩ := choose_floor B.hn B.hw hp ht
  exact ⟨c, (B.centered_minimum hS hp hc).minimum⟩

/-- Corollary 1 and the sharp bound (7) in the original coordinates. -/
theorem original_trace_corollary :
    let B := SpectralMap.ofPosDef hS
    (B.family hp).mp ≤ τ → ∃ c, B.CenteredMinimum hp τ c := by
  let B := SpectralMap.ofPosDef hS
  dsimp only
  intro ht
  obtain ⟨c, hc⟩ := choose_floor B.hn B.hw hp ht
  exact ⟨c, B.centered_minimum hS hp hc⟩

end Rerandomization.Gaussian
