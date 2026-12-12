module

public import Rerandomization.MomentCovariance
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Set Filter
noncomputable section

namespace Rerandomization.Duality

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    {A B : Set Ω} {Q : Ω → ℝ} {t p : ℝ}

/-- Data at one quantile. No continuity or uniqueness of the quantile is required. -/
structure Quantile (ν : Measure Ω) (Q : Ω → ℝ) (B : Set Ω) (t p : ℝ) : Prop where
  pos : 0 < p
  measurable : MeasurableSet B
  mass : ν.real B = p
  level : ∀ x, x ∈ B ↔ Q x ≤ t

def mean (ν : Measure Ω) (p : ℝ) (A : Set Ω) (Q : Ω → ℝ) :=
  (∫ x in A, Q x ∂ν) / p

def gap (A B : Set Ω) (Q : Ω → ℝ) (t : ℝ) :=
  (symmDiff A B).indicator (fun x => |Q x - t|)

omit [MeasurableSpace Ω] in
theorem gap_nonneg : 0 ≤ gap A B Q t := by
  intro x
  exact indicator_nonneg (fun _ _ => abs_nonneg _) x

theorem Quantile.mean_sub (h : Quantile ν Q B t p)
    (ha : MeasurableSet A) (hm : ν.real A = p) (hi : Integrable Q ν) :
    mean ν p A Q - mean ν p B Q = (∫ x, gap A B Q t x ∂ν) / p := by
  have e : gap A B Q t = A.indicator (fun x => Q x - t) -
      B.indicator (fun x => Q x - t) := by
    funext x
    by_cases ax : x ∈ A <;> by_cases bx : x ∈ B
    · simp [gap, indicator, mem_symmDiff, ax, bx]
    · have ht := lt_of_not_ge (mt (h.level x).mpr bx)
      simp [gap, indicator, mem_symmDiff, ax, bx, abs_of_pos (sub_pos.mpr ht)]
    · have ht := (h.level x).mp bx
      simp [gap, indicator, mem_symmDiff, ax, bx, abs_of_nonpos (sub_nonpos.mpr ht)]
    · simp [gap, indicator, mem_symmDiff, ax, bx]
  have hc : Integrable (fun x => Q x - t) ν := hi.sub (integrable_const t)
  rw [e, integral_sub' (hc.indicator ha) (hc.indicator h.measurable),
    integral_indicator ha, integral_indicator h.measurable,
    integral_sub hi.integrableOn (integrable_const t),
    integral_sub hi.integrableOn (integrable_const t),
    setIntegral_const, setIntegral_const, hm, h.mass, sub_sub_sub_cancel_right]
  exact (sub_div _ _ _).symm

theorem ae_eq_of_gap_zero (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hi : Integrable Q ν) (ht : ∀ᵐ x ∂ν, Q x ≠ t)
    (hz : (∫ x, gap A B Q t x ∂ν) = 0) : A =ᵐ[ν] B := by
  have hg : Integrable (gap A B Q t) ν :=
    (hi.sub (integrable_const t)).abs.indicator (ha.symmDiff hb)
  filter_upwards [(integral_eq_zero_iff_of_nonneg gap_nonneg hg).mp hz, ht] with x hx hxt
  have hmem : x ∉ symmDiff A B := by
    intro h
    exact (abs_ne_zero.mpr (sub_ne_zero.mpr hxt)) (by simpa [gap, h] using hx)
  simp only [mem_symmDiff] at hmem
  tauto

variable {ι : Type} [Fintype ι] {Y : Ω → ℝ} {R : ι → Ω → ℝ}
    {u : ι → ℝ} {n : ι → ℕ} {τ : ℝ}

def score (Y : Ω → ℝ) (R : ι → Ω → ℝ) (u : ι → ℝ) (x : Ω) :=
  Y x + ∑ i, u i * R i x

def bound (ν : Measure Ω) (p : ℝ) (B : Set Ω) (Q : Ω → ℝ)
    (n : ι → ℕ) (u : ι → ℝ) (τ : ℝ) :=
  mean ν p B Q - τ * ∑ i, (n i : ℝ) * u i

def slack (ν : Measure Ω) (p : ℝ) (A : Set Ω) (R : ι → Ω → ℝ)
    (n : ι → ℕ) (u : ι → ℝ) (τ : ℝ) (i : ι) :=
  u i * ((n i : ℝ) * τ - mean ν p A (R i))

variable (hy : Integrable Y ν) (hr : ∀ i, Integrable (R i) ν)
include hy hr

omit [IsFiniteMeasure ν] in
theorem score_integrable (u : ι → ℝ) : Integrable (score Y R u) ν :=
  hy.add (integrable_finsetSum _ fun i _ => (hr i).const_mul (u i))

omit [IsFiniteMeasure ν] in
theorem mean_score (u : ι → ℝ) (p : ℝ) (A : Set Ω) :
    mean ν p A (score Y R u) = mean ν p A Y + ∑ i, u i * mean ν p A (R i) := by
  have hi (i : ι) (_ : i ∈ Finset.univ) :
      Integrable (fun x => u i * R i x) (ν.restrict A) := (hr i).integrableOn.const_mul _
  unfold mean score
  rw [integral_add hy.integrableOn (integrable_finsetSum _ hi),
    integral_finsetSum _ hi, add_div, Finset.sum_div]
  simp only [integral_const_mul, mul_div_assoc]

theorem decomposition (h : Quantile ν (score Y R u) B t p)
    (ha : MeasurableSet A) (hm : ν.real A = p) (n : ι → ℕ) (τ : ℝ) :
    mean ν p A Y - bound ν p B (score Y R u) n u τ =
      (∫ x, gap A B (score Y R u) t x ∂ν) / p + ∑ i, slack ν p A R n u τ i := by
  rw [← h.mean_sub ha hm (score_integrable hy hr u), mean_score hy hr]
  unfold bound slack
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  have he : ∑ i, u i * ((n i : ℝ) * τ) = ∑ i, τ * ((n i : ℝ) * u i) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [he]
  ring

theorem attain (h : Quantile ν (score Y R u) B t p)
    (hc : ∀ i, slack ν p B R n u τ i = 0) :
    mean ν p B Y = bound ν p B (score Y R u) n u τ := by
  apply sub_eq_zero.mp
  rw [decomposition hy hr h h.measurable h.mass]
  simp [gap, hc]

variable (h : Quantile ν (score Y R u) B t p)
    (ha : MeasurableSet A) (hm : ν.real A = p)
    (hu : ∀ i, 0 ≤ u i) (hf : ∀ i, mean ν p A (R i) ≤ (n i : ℝ) * τ)
include h ha hm hu hf

theorem gap_le :
    (∫ x, gap A B (score Y R u) t x ∂ν) / p ≤
      mean ν p A Y - bound ν p B (score Y R u) n u τ := by
  rw [decomposition hy hr h ha hm]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
    mul_nonneg (hu i) (sub_nonneg.mpr (hf i)))

theorem lower_bound : bound ν p B (score Y R u) n u τ ≤ mean ν p A Y :=
  sub_nonneg.mp (le_trans (div_nonneg (integral_nonneg gap_nonneg) h.pos.le)
    (gap_le hy hr h ha hm hu hf))

theorem ae_eq_of_attain (ht : ∀ᵐ x ∂ν, score Y R u x ≠ t)
    (he : mean ν p A Y = bound ν p B (score Y R u) n u τ) : A =ᵐ[ν] B := by
  apply ae_eq_of_gap_zero ha h.measurable (score_integrable hy hr u) ht
  have hg := gap_le hy hr h ha hm hu hf
  rw [he, sub_self, div_le_iff₀ h.pos, zero_mul] at hg
  exact le_antisymm hg (integral_nonneg gap_nonneg)

theorem complementary_of_attain
    (he : mean ν p A Y = bound ν p B (score Y R u) n u τ) (i : ι) :
    slack ν p A R n u τ i = 0 := by
  have hn (j : ι) : 0 ≤ slack ν p A R n u τ j :=
    mul_nonneg (hu j) (sub_nonneg.mpr (hf j))
  apply le_antisymm _ (hn i)
  calc
    _ ≤ ∑ j, slack ν p A R n u τ j :=
      Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)
    _ ≤ mean ν p A Y - bound ν p B (score Y R u) n u τ := by
      rw [decomposition hy hr h ha hm]
      exact le_add_of_nonneg_left (div_nonneg (integral_nonneg gap_nonneg) h.pos.le)
    _ = 0 := sub_eq_zero.mpr he

/-- compare A to a complementary quantile B. -/
theorem ae_eq_of_le_complementary (ht : ∀ᵐ x ∂ν, score Y R u x ≠ t)
    (hc : ∀ i, slack ν p B R n u τ i = 0)
    (hle : mean ν p A Y ≤ mean ν p B Y) : A =ᵐ[ν] B := by
  rw [attain hy hr h hc] at hle
  exact ae_eq_of_attain hy hr h ha hm hu hf ht
    (le_antisymm hle (lower_bound hy hr h ha hm hu hf))

omit hy hr h ha hm hu hf
open scoped Classical

/-- Quadratic form version of K ≤ τ I. No block symmetry is required. -/
def CovarianceCap (K : BlockCoord n → BlockCoord n → ℝ) (τ : ℝ) : Prop :=
  ∀ z : BlockCoord n → ℝ,
    (∑ a, z a * ∑ b, K a b * z b) ≤ τ * ∑ a, (z a)^2

variable {K : BlockCoord n → BlockCoord n → ℝ}

theorem CovarianceCap.diag (hk : CovarianceCap K τ) (a : BlockCoord n) : K a a ≤ τ := by
  simpa [mul_ite, ite_mul, ite_pow] using hk (fun b => if b = a then 1 else 0)

omit [IsFiniteMeasure ν] in
theorem CovarianceCap.block (hk : CovarianceCap K τ)
    (htrace : ∀ i, mean ν p A (R i) = ∑ j : Fin (n i), K ⟨i,j⟩ ⟨i,j⟩)
    (i : ι) : mean ν p A (R i) ≤ (n i : ℝ) * τ := by
  rw [htrace]
  calc
    _ ≤ ∑ _ : Fin (n i), τ := Finset.sum_le_sum fun j _ => hk.diag ⟨i,j⟩
    _ = _ := by simp [nsmul_eq_mul]

/- For a centered conditional law the diagonal covariance entries are raw
second moments. Summing those entries needs no off-diagonal identities. -/
omit [IsFiniteMeasure ν] [Fintype ι] in
theorem block_trace {X : BlockCoord n → Ω → ℝ}
    (hi : ∀ a, Integrable (fun x => X a x ^ 2) ν)
    (hz : ∀ a, mean ν p A (X a) = 0)
    (hd : ∀ a, K a a = mean ν p A (fun x => X a x ^ 2) - mean ν p A (X a) ^ 2)
    (hs : ∀ i x, R i x = ∑ j : Fin (n i), X ⟨i,j⟩ x ^ 2) (i : ι) :
    mean ν p A (R i) = ∑ j : Fin (n i), K ⟨i,j⟩ ⟨i,j⟩ := by
  simp only [hd, hz, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  unfold mean
  simp_rw [hs]
  rw [integral_finsetSum _ (fun j _ => (hi ⟨i,j⟩).integrableOn), Finset.sum_div]

include hy hr h ha hm hu in
theorem lower_bound_of_covariance (hk : CovarianceCap K τ)
    (htrace : ∀ i, mean ν p A (R i) = ∑ j : Fin (n i), K ⟨i,j⟩ ⟨i,j⟩) :
    bound ν p B (score Y R u) n u τ ≤ mean ν p A Y :=
  lower_bound hy hr h ha hm hu (hk.block htrace)

end Rerandomization.Duality
