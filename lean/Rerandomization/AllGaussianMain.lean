module

public import Rerandomization.AllFeasibility
public import Rerandomization.AllDuality

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace Rerandomization.Gaussian
open Duality Calibration

variable {ι : Type} [Fintype ι] {n : ι → ℕ} {w : ι → ℝ} {p τ c : ℝ}

def AllFeasible (p τ : ℝ) (A : Set (BlockCoord n → ℝ)) : Prop :=
  MeasurableSet A ∧ (law n).real A = p ∧ V p A ≤ τ

variable [Nonempty ι] (hn : ∀ i, 0 < n i) (hw : ∀ i, 0 < w i) (hp : p ∈ Ioo (0:ℝ) 1)

/-- The endpoint rules apply simultaneously when the two caps coincide. -/
structure FloorChoice (D : FloorModel ι (law n)) (τ c : ℝ) : Prop where
  mem : c ∈ Icc D.a D.b
  lower : τ = D.mp → c = D.b
  interior : τ ∈ Ioo D.mp (D.M D.a) → c ∈ Ioo D.a D.b ∧
    ∀ d ∈ Icc D.a D.b, D.M d = τ → d = c
  upper : D.M D.a ≤ τ → c = D.a
  active : τ ≤ D.M D.a → D.M c = τ
  slack : D.M D.a < τ → D.M c < τ
  optimal : D.Optimal τ c

attribute [local instance] full_support

theorem continuous_M : Continuous (model hn hw hp).M := by
  let D := model hn hw hp
  exact continuous_family D.geom D.hr D.hn D.cand D.ht D.null

theorem mp_lt_iff :
    let D := model hn hw hp
    D.mp < D.M D.a ↔ D.a < D.b := by
  let D := model hn hw hp
  have h := main_theorem hn hw hp
  constructor
  · intro ht
    exact (D.lower D.hi).lt_of_ne fun he => ht.ne (h.isotropic he).1.symm
  · intro hab
    exact h.endpoints.1.symm.trans_lt
      (h.decreasing hab (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab)

theorem choose_floor (hτ : (model hn hw hp).mp ≤ τ) :
    ∃ c, FloorChoice (model hn hw hp) τ c := by
  let D := model hn hw hp
  have h := main_theorem hn hw hp
  have hab : D.a ≤ D.b := D.lower D.hi
  rcases le_or_gt (D.M D.a) τ with hu | hu
  · refine ⟨D.a, left_mem_Icc.mpr hab, ?_, fun ht => (hu.not_gt ht.2).elim,
      fun _ => rfl, fun ht => le_antisymm hu ht, fun ht => ht, h.inactive τ hu⟩
    intro he
    exact hab.eq_or_lt.resolve_right fun hlt =>
      ((mp_lt_iff hn hw hp).mpr hlt).not_ge (hu.trans_eq he)
  rcases hτ.eq_or_lt with he | hl
  · subst τ
    exact ⟨D.b, right_mem_Icc.mpr hab, fun _ => rfl, fun ht => (lt_irrefl _ ht.1).elim,
      fun ht => (hu.not_ge ht).elim, fun _ => h.endpoints.1,
      fun ht => (hu.asymm ht).elim, h.ball.1⟩
  · obtain ⟨d, hd, hm, ho, he⟩ := h.interior τ ⟨hl, hu⟩
    exact ⟨d, Ioo_subset_Icc_self hd, fun ht => (hl.ne ht.symm).elim, fun _ => ⟨hd, he⟩,
      fun ht => (hu.not_ge ht).elim, fun _ => hm, fun ht => (hu.asymm ht).elim, ho⟩

structure AllRegimes (D : FloorModel ι (law n)) : Prop where
  continuous : Continuous D.M
  endpoints : D.M D.b = D.mp ∧ D.mp ≤ D.M D.a
  isotropic : D.a = D.b → D.M D.a = D.mp ∧ D.B D.a = D.B D.b
  anisotropic : D.a < D.b → D.mp < D.M D.a ∧ StrictAntiOn D.M (Icc D.a D.b)
  feasible : ∀ t, (∃ A : Set (BlockCoord n → ℝ), AllFeasible D.p t A) ↔ D.mp ≤ t
  bottom : ∀ A, MeasurableSet A → (law n).real A = D.p →
    (V D.p A ≤ D.mp ↔ A =ᵐ[law n] D.B D.b)
  choice : ∀ t, D.mp ≤ t → ∃ d, FloorChoice D t d

theorem all_regimes : AllRegimes (model hn hw hp) := by
  have h := main_theorem hn hw hp
  exact ⟨continuous_M hn hw hp, h.endpoints, h.isotropic,
    fun hab => ⟨(mp_lt_iff hn hw hp).mpr hab, h.decreasing hab⟩,
    all_feasible_iff hn hw hp, fun _ => feasible_at_mp_iff hn hw hp,
    fun _ => choose_floor hn hw hp⟩

theorem equal_weights (he : ∀ i j, w i = w j) :
    let D := model hn hw hp
    D.a = D.b ∧ D.M D.a = D.mp ∧ D.B D.a = D.B D.b := by
  let D := model hn hw hp
  have hab : D.a = D.b := he D.lo D.hi
  exact ⟨hab, (all_regimes hn hw hp).isotropic hab⟩

theorem distinct_weights {i j : ι} (hij : w i < w j) :
    let D := model hn hw hp
    D.mp < D.M D.a ∧ StrictAntiOn D.M (Icc D.a D.b) := by
  let D := model hn hw hp
  exact (all_regimes hn hw hp).anisotropic ((D.lower i).trans_lt (hij.trans_le (D.upper j)))

/-- The same value, evaluated with the original weights, for both objectives. -/
structure AllOptimum (D : FloorModel ι (law n)) (w : ι → ℝ) (τ c : ℝ) : Prop where
  feasible : AllFeasible D.p τ (D.B c)
  variance : V D.p (D.B c) = D.M c
  centered : coordMean D.p (D.B c) = 0
  value : D.loss (D.B c) = ∑ i, w i * mean (law n) D.p (D.B c) (block n i)
  strong : ∀ A, AllFeasible D.p τ A →
    D.loss (D.B c) + form n w (coordMean D.p A) ≤ D.loss A ∧
    (D.loss A = D.loss (D.B c) + form n w (coordMean D.p A) ↔ A =ᵐ[law n] D.B c)
  loss : ∀ A, AllFeasible D.p τ A →
    D.loss (D.B c) ≤ D.loss A ∧ (D.loss A = D.loss (D.B c) ↔ A =ᵐ[law n] D.B c)
  trace : ∀ A, AllFeasible D.p τ A →
    D.loss (D.B c) ≤ D.loss A - form n w (coordMean D.p A) ∧
    (D.loss A - form n w (coordMean D.p A) = D.loss (D.B c) ↔ A =ᵐ[law n] D.B c)

theorem loss_original_weights (A : Set (BlockCoord n → ℝ)) :
    (model hn hw hp).loss A = ∑ i, w i * mean (law n) p A (block n i) := by
  have h := mean_shift_form p A w 0
  simp only [sub_zero] at h
  exact h

theorem loss_congr {A B : Set (BlockCoord n → ℝ)} (he : A =ᵐ[law n] B) :
    (model hn hw hp).loss A = (model hn hw hp).loss B := by
  unfold FloorModel.loss mean
  rw [setIntegral_congr_set he]

theorem AllOptimum.trace_value {D : FloorModel ι (law n)} (h : AllOptimum D w τ c) :
    D.loss (D.B c) - form n w (coordMean D.p (D.B c)) = D.loss (D.B c) :=
  (h.trace _ h.feasible).2.mpr (Filter.Eventually.of_forall fun _ => Iff.rfl)

theorem all_optimum (hc : FloorChoice (model hn hw hp) τ c) :
    AllOptimum (model hn hw hp) w τ c := by
  let D := model hn hw hp
  have hf := hc.optimal.1
  have compare (A) (ha : AllFeasible p τ A) :=
    all_floor_compare hn hw hp hc.optimal ha.1 ha.2.1 ha.2.2
  refine ⟨⟨hf.1.1, hf.1.2.1, hf.2⟩, D.variance c, floor_mean_zero hn hw hp c,
    loss_original_weights hn hw hp _, compare, ?_, ?_⟩
  · intro A ha
    obtain ⟨hle, he⟩ := compare A ha
    have h := le_add_of_nonneg_right (a := D.loss (D.B c)) (mean_penalty_nonneg hw p A)
    exact ⟨h.trans hle, fun e => he.mp (le_antisymm (e.le.trans h) hle),
      loss_congr hn hw hp⟩
  · intro A ha
    obtain ⟨hle, he⟩ := compare A ha
    exact ⟨le_sub_iff_add_le.mpr hle, sub_eq_iff_eq_add.trans he⟩

/-- Theorem 1 in whitened coordinates, ranging over all measurable competitors. -/
theorem all_main_theorem :
    let D := model hn hw hp
    AllRegimes D ∧ ∀ t, D.mp ≤ t → ∃ d, FloorChoice D t d ∧ AllOptimum D w t d := by
  refine ⟨all_regimes hn hw hp, fun t ht => ?_⟩
  obtain ⟨d, hd⟩ := choose_floor hn hw hp ht
  exact ⟨d, hd, all_optimum hn hw hp hd⟩

/-- Corollary 1. The centered minimum equals the original minimum.
The equality test uses the strict shifted-ellipsoid comparison via equation (7). -/
theorem all_trace_corollary (hc : FloorChoice (model hn hw hp) τ c) :
    let D := model hn hw hp
    D.loss (D.B c) - form n w (coordMean p (D.B c)) = D.loss (D.B c) ∧
    ∀ A, AllFeasible p τ A →
      D.loss (D.B c) ≤ D.loss A - form n w (coordMean p A) ∧
      (D.loss A - form n w (coordMean p A) = D.loss (D.B c) ↔ A =ᵐ[law n] D.B c) := by
  have h := all_optimum hn hw hp hc
  exact ⟨h.trace_value, h.trace⟩

end Rerandomization.Gaussian
