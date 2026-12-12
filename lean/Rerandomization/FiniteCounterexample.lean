module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-! Section 4.2. Uniform randomization of two of four units, with deterministic selection. -/
@[expose] public section
noncomputable section

namespace Rerandomization.FiniteCounterexample

open Finset

def s : ℝ := Real.sqrt (3 / 14)

theorem s_pos : 0 < s := Real.sqrt_pos.2 (by norm_num)

theorem s_sq : s ^ 2 = 3 / 14 := Real.sq_sqrt (by norm_num)

def score (i : Fin 4) : ℤ := if i = 0 then 3 else if i = 1 then -2 else if i = 2 then -1 else 0

def W (i : Fin 4) : ℝ := s * score i

theorem total : ∑ i, W i = 0 := by
  norm_num [Fin.sum_univ_succ, W, score]
  ring

theorem sample_variance : (∑ i, (W i - (∑ j, W j) / 4) ^ 2) / 3 = 1 := by
  rw [total]
  norm_num [Fin.sum_univ_succ, W, score]
  linarith [s_sq]

def assignments : Finset (Finset (Fin 4)) := univ.powersetCard 2

theorem six : assignments.card = 6 := by decide

/-- The treated and control means use their respective potential outcomes. -/
def diff (y₁ y₀ : Fin 4 → ℝ) (t : Finset (Fin 4)) : ℝ :=
  (∑ i ∈ t, y₁ i) / 2 - (∑ i ∈ univ \ t, y₀ i) / 2

def D (t : Finset (Fin 4)) : ℝ := Real.sqrt (2 * 2 / 4) * diff W W t

def code (t : Finset (Fin 4)) : ℤ := ∑ i ∈ t, score i

theorem D_eq (t : Finset (Fin 4)) : D t = s * code t := by
  have h := sum_sdiff (f := W) (subset_univ t)
  rw [total] at h
  unfold D diff
  rw [show (2 * 2 / 4 : ℝ) = 1 by norm_num, Real.sqrt_one, one_mul]
  have ht : (∑ i ∈ t, W i) = s * code t := by
    simp [W, code, mul_sum]
  linarith

theorem scaled (t : Finset (Fin 4)) : D t / s = code t := by
  rw [D_eq, mul_div_cancel_left₀ _ s_pos.ne']

def support : Finset ℤ := {-3, -2, -1, 1, 2, 3}

theorem values : assignments.image code = support := by decide

theorem unique_code : Set.InjOn code (↑assignments) := by
  rw [← card_image_iff, values, six]
  decide

def selected (A : Finset ℤ) := assignments.filter fun t => code t ∈ A

theorem selected_image {A : Finset ℤ} (ha : A ⊆ support) :
    (selected A).image code = A := by
  ext u
  constructor
  · rintro hu
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
    exact (mem_filter.mp ht).2
  · intro hu
    have hv := ha hu
    rw [← values] at hv
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨t, mem_filter.mpr ⟨ht, hu⟩, rfl⟩

theorem recover {B : Finset (Finset (Fin 4))} (hb : B ⊆ assignments) :
    selected (B.image code) = B := by
  ext t
  rw [selected, mem_filter]
  constructor
  · rintro ⟨ht, hu⟩
    obtain ⟨u, h, e⟩ := mem_image.mp hu
    rwa [← unique_code (hb h) ht e]
  · exact fun h => ⟨hb h, mem_image_of_mem code h⟩

theorem selected_inj (A : Finset ℤ) : Set.InjOn code (↑(selected A)) :=
  unique_code.mono (filter_subset _ _)

theorem selected_card {A : Finset ℤ} (ha : A ⊆ support) : (selected A).card = A.card := by
  rw [← card_image_iff.mpr (selected_inj A), selected_image ha]

/-- Fraction of all balanced assignments retained. -/
def mass (A : Finset ℤ) : ℝ := ((selected A).card : ℝ) / assignments.card

theorem uniform {u : ℤ} (hu : u ∈ support) : mass {u} = 1 / 6 := by
  rw [mass, selected_card (singleton_subset_iff.mpr hu), six, card_singleton]
  norm_num

def pairs := support.powersetCard 2

theorem fifteen : pairs.card = 15 := by
  rw [pairs, card_powersetCard, show support.card = 6 by decide]
  decide

theorem third (A : Finset ℤ) : A ⊆ support ∧ mass A = 1 / 3 ↔ A ∈ pairs := by
  rw [pairs, mem_powersetCard]
  refine and_congr_right fun ha => ?_
  rw [mass, selected_card ha, six]
  have h : (A.card : ℝ) = 2 ↔ A.card = 2 := by norm_cast
  rw [← h]
  push_cast
  constructor <;> intro h' <;> linarith

theorem split_pair {A : Finset ℤ} (ha : A ∈ pairs) :
    ∃ u ∈ support, ∃ v ∈ support, u ≠ v ∧ A = {u, v} := by
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp ha
  obtain ⟨u, v, h, rfl⟩ := card_eq_two.mp hc
  exact ⟨u, hs (by simp), v, hs (by simp), h, rfl⟩

/-- Conditional expectation by counting retained assignments with equal weight. -/
def avg (A : Finset ℤ) (f : Finset (Fin 4) → ℝ) : ℝ :=
  (∑ t ∈ selected A, f t) / (selected A).card

def V (A : Finset ℤ) : ℝ := avg A fun t => (D t - avg A D) ^ 2

def L (A : Finset ℤ) : ℝ := avg A fun t => D t ^ 2

variable {u v : ℤ}

theorem avg_pair (hu : u ∈ support) (hv : v ∈ support) (hne : u ≠ v) (f : ℝ → ℝ) :
    (avg {u, v} fun t => f (D t)) = (f (s * u) + f (s * v)) / 2 := by
  have ha : ({u, v} : Finset ℤ) ⊆ support := insert_subset hu (singleton_subset_iff.mpr hv)
  have h := sum_image (f := fun z : ℤ => f (s * z)) (selected_inj {u, v})
  rw [selected_image ha, sum_pair hne] at h
  simp only [avg, D_eq, ← h, selected_card ha, card_pair hne, Nat.cast_ofNat]

theorem mean_pair (hu : u ∈ support) (hv : v ∈ support) (hne : u ≠ v) :
    avg {u, v} D = s * (u + (v : ℝ)) / 2 := by
  rw [mul_add]
  exact avg_pair hu hv hne id

theorem variance_pair (hu : u ∈ support) (hv : v ∈ support) (hne : u ≠ v) :
    V {u, v} = 3 * ((u : ℝ) - v) ^ 2 / 56 := by
  rw [V, avg_pair hu hv hne (fun x => (x - avg {u, v} D) ^ 2), mean_pair hu hv hne]
  calc
    _ = s ^ 2 * ((u : ℝ) - v) ^ 2 / 4 := by ring
    _ = _ := by rw [s_sq]; ring

theorem loss_pair (hu : u ∈ support) (hv : v ∈ support) (hne : u ≠ v) :
    L {u, v} = 3 * ((u : ℝ) ^ 2 + (v : ℝ) ^ 2) / 28 := by
  rw [L, avg_pair hu hv hne (fun x => x ^ 2)]
  calc
    _ = s ^ 2 * ((u : ℝ) ^ 2 + (v : ℝ) ^ 2) / 2 := by ring
    _ = _ := by rw [s_sq]; ring

def Feasible (A : Finset ℤ) : Prop := A ⊆ support ∧ mass A = 1 / 3 ∧ V A ≤ 1 / 18

def adjacent : Finset (Finset ℤ) := {{-3, -2}, {-2, -1}, {1, 2}, {2, 3}}

theorem four : adjacent.card = 4 := by decide

theorem unit_gap (hu : u ∈ support) (hv : v ∈ support) (hne : u ≠ v) :
    V {u, v} ≤ 1 / 18 ↔ (u - v) ^ 2 = 1 := by
  rw [variance_pair hu hv hne]
  have h : (u - v) ^ 2 > 0 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  constructor
  · intro hle
    have hlt : ((u : ℝ) - v) ^ 2 < 2 := by linarith
    have hlt' : (u - v) ^ 2 < 2 := by exact_mod_cast hlt
    omega
  · intro he
    rw [show ((u : ℝ) - v) ^ 2 = 1 by exact_mod_cast he]
    norm_num

theorem feasible_iff (A : Finset ℤ) : Feasible A ↔ A ∈ adjacent := by
  have enum : ∀ a ∈ support, ∀ b ∈ support, a ≠ b →
      ((a - b) ^ 2 = 1 ↔ ({a, b} : Finset ℤ) ∈ adjacent) := by decide
  rw [Feasible, ← and_assoc, third]
  by_cases ha : A ∈ pairs
  · obtain ⟨u, hu, v, hv, hne, rfl⟩ := split_pair ha
    rw [and_iff_right ha, unit_gap hu hv hne, enum u hu v hv hne]
  · have sub : adjacent ⊆ pairs := by decide
    simp [ha, mt (@sub A) ha]

/-- Reflection acts on D/s, with s strictly positive. -/
def Symmetric (A : Finset ℤ) : Prop := A.image (fun z => -z) = A

theorem symmetric_bound {A : Finset ℤ} (ha : A ∈ pairs) (hs : Symmetric A) :
    3 / 14 ≤ V A ∧ ¬ Feasible A := by
  obtain ⟨a, h, b, k, ne, rfl⟩ := split_pair ha
  have enum : ∀ i ∈ support, ∀ j ∈ support, i ≠ j →
      ({i, j} : Finset ℤ).image (fun z => -z) = {i, j} → 4 ≤ (i - j) ^ 2 := by decide
  have lb : (4 : ℝ) ≤ ((a : ℝ) - b) ^ 2 := by exact_mod_cast enum a h b k ne hs
  have hv : 3 / 14 ≤ V {a, b} := by rw [variance_pair h k ne]; linarith
  exact ⟨hv, fun hf => by linarith [hf.2.2]⟩

def best : Finset (Finset ℤ) := {{-2, -1}, {1, 2}}

theorem two : best.card = 2 := by decide

theorem feasible_values {A : Finset ℤ} (hf : Feasible A) :
    V A = 3 / 56 ∧ L A = if A ∈ best then 15 / 28 else 39 / 28 := by
  have ha := (third A).mp ⟨hf.1, hf.2.1⟩
  obtain ⟨a, h, b, k, ne, rfl⟩ := split_pair ha
  have gap := (unit_gap h k ne).mp hf.2.2
  have enum : ∀ i ∈ support, ∀ j ∈ support, ({i, j} : Finset ℤ) ∈ adjacent →
      i ^ 2 + j ^ 2 = if ({i, j} : Finset ℤ) ∈ best then 5 else 13 := by decide
  have hl := enum a h b k ((feasible_iff _).mp hf)
  rw [variance_pair h k ne, loss_pair h k ne,
    show ((a : ℝ) - b) ^ 2 = 1 by exact_mod_cast gap]
  constructor
  · norm_num
  · split at hl <;> rename_i hb
    · rw [ite_eq_left hb, show (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = 5 by exact_mod_cast hl]
      norm_num
    · rw [ite_eq_right hb, show (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = 13 by exact_mod_cast hl]
      norm_num

def Optimal (loss : Finset ℤ → ℝ) (A : Finset ℤ) : Prop :=
  Feasible A ∧ ∀ B, Feasible B → loss A ≤ loss B

theorem raw_optimal (A : Finset ℤ) : Optimal L A ↔ A ∈ best := by
  have sub : best ⊆ adjacent := by decide
  constructor
  · rintro ⟨hf, hmin⟩
    have hw : Feasible {1, 2} := (feasible_iff _).mpr (by decide)
    have hle := hmin _ hw
    rw [(feasible_values hf).2, (feasible_values hw).2,
      ite_eq_left (show ({1, 2} : Finset ℤ) ∈ best by decide)] at hle
    have hb : A ∈ best := by
      by_contra hn
      rw [ite_eq_right hn] at hle
      norm_num at hle
    exact hb
  · intro hb
    have hf := (feasible_iff A).mpr (sub hb)
    refine ⟨hf, fun B h => ?_⟩
    rw [(feasible_values hf).2, ite_eq_left hb, (feasible_values h).2]
    split <;> norm_num

theorem centered_optimal (A : Finset ℤ) :
    Optimal V A ↔ A ∈ adjacent := by
  rw [← feasible_iff]
  refine ⟨fun h => h.1, fun hf => ⟨hf, fun B h => ?_⟩⟩
  rw [(feasible_values hf).1, (feasible_values h).1]

theorem minima {A : Finset ℤ} :
    (Optimal L A → L A = 15 / 28) ∧ (Optimal V A → V A = 3 / 56) := by
  refine ⟨fun h => ?_, fun h => (feasible_values h.1).1⟩
  rw [(feasible_values h.1).2, ite_eq_left ((raw_optimal A).mp h)]

def effect (y₁ y₀ : Fin 4 → ℝ) : ℝ := (∑ i, (y₁ i - y₀ i)) / 4

theorem bias :
    effect W W = 0 ∧ Optimal L {1, 2} ∧
    avg {1, 2} (diff W W) = 3 * s / 2 ∧ effect W W < avg {1, 2} (diff W W) := by
  have he : effect W W = 0 := by simp [effect]
  have hb : ({1, 2} : Finset ℤ) ∈ best := by decide
  have hdiff : diff W W = D := by
    funext t
    rw [D, show (2 * 2 / 4 : ℝ) = 1 by norm_num, Real.sqrt_one, one_mul]
  have hmean : avg {1, 2} (diff W W) = 3 * s / 2 := by
    rw [hdiff, mean_pair (by decide) (by decide) (by decide)]
    norm_num
    ring
  refine ⟨he, (raw_optimal _).mpr hb, hmean, ?_⟩
  rw [he, hmean]
  linarith [s_pos]

end Rerandomization.FiniteCounterexample
