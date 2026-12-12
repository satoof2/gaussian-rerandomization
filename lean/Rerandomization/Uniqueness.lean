module

public import Rerandomization.Duality
public import Rerandomization.Order
public import Rerandomization.Continuity
import Mathlib.Tactic.Linarith

@[expose] public section
open MeasureTheory Set Filter
open scoped Classical
noncomputable section

namespace Rerandomization.Calibration

variable {ι : Type} {Ω : Type*}

def multiplier (lam : ι → ℝ) (c : ℝ) (i : ι) := max (c - lam i) 0

theorem multiplier_nonneg (lam : ι → ℝ) (c : ℝ) (i : ι) :
    0 ≤ multiplier lam c i := le_max_right _ _

theorem weight_eq (lam : ι → ℝ) (c : ℝ) (i : ι) :
    lam i + multiplier lam c i = max (lam i) c := by
  unfold multiplier
  rw [add_max, add_zero, add_sub_cancel, max_comm]

variable [Fintype ι] [MeasurableSpace Ω]
open Duality

/-- quantile data and moment order at one floor. -/
structure Candidate (ν : Measure Ω) (Y : Ω → ℝ) (R : ι → Ω → ℝ)
    (lam : ι → ℝ) (n : ι → ℕ) (p c : ℝ) (B : Set Ω) (t : ℝ) (v : ι → ℝ) : Prop where
  quantile : Quantile ν (score Y R (multiplier lam c)) B t p
  levelNull : ∀ᵐ x ∂ν, score Y R (multiplier lam c) x ≠ t
  moment : ∀ i, mean ν p B (R i) = (n i : ℝ) * v i
  order : ∀ i j, max (lam i) c ≤ max (lam j) c → v j ≤ v i

variable {ν : Measure Ω} {Y : Ω → ℝ} {R : ι → Ω → ℝ} {lam v v' : ι → ℝ}
    {n : ι → ℕ} {p c d t s τ : ℝ} {A B : Set Ω}

namespace Candidate
variable [Nonempty ι] (h : Candidate ν Y R lam n p c B t v)
include h

theorem feasible (i : ι) : mean ν p B (R i) ≤ (n i : ℝ) * maxVarianceRatio v := by
  rw [h.moment]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simpa [ite_mul] using weightedRatio_le_max v (fun k => if k = i then 1 else 0)
    (by intro k; split <;> norm_num) (by simp)

theorem complementary (i : ι) :
    slack ν p B R n (multiplier lam c) (maxVarianceRatio v) i = 0 := by
  unfold slack
  rcases le_total (lam i) c with hi | hi
  · rw [h.moment, Ellipsoid.floor_max h.order i hi, sub_self, mul_zero]
  · rw [multiplier, max_eq_right (sub_nonpos.mpr hi), zero_mul]

variable [IsFiniteMeasure ν] (hy : Integrable Y ν) (hr : ∀ i, Integrable (R i) ν)
include hy hr

/-- Optimal among equal-mass sets satisfying the block bounds, with a.e. uniqueness. -/
theorem optimal_unique (ha : MeasurableSet A) (hm : ν.real A = p)
    (hf : ∀ i, mean ν p A (R i) ≤ (n i : ℝ) * maxVarianceRatio v) :
    mean ν p B Y ≤ mean ν p A Y ∧ (mean ν p A Y ≤ mean ν p B Y → A =ᵐ[ν] B) := by
  refine ⟨?_, ae_eq_of_le_complementary hy hr h.quantile ha hm
    (multiplier_nonneg lam c) hf h.levelNull h.complementary⟩
  rw [attain hy hr h.quantile h.complementary]
  exact lower_bound hy hr h.quantile ha hm (multiplier_nonneg lam c) hf

theorem same_max (g : Candidate ν Y R lam n p d A s v')
    (he : maxVarianceRatio v = maxVarianceRatio v') :
    mean ν p B Y = mean ν p A Y ∧ B =ᵐ[ν] A := by
  have hb := h.optimal_unique hy hr g.quantile.measurable g.quantile.mass (by rw [he]; exact g.feasible)
  have ha := g.optimal_unique hy hr h.quantile.measurable h.quantile.mass (by rw [← he]; exact h.feasible)
  exact ⟨le_antisymm hb.1 ha.1, ha.2 hb.1⟩

end Candidate

omit [Fintype ι] in
/-- Realize a prescribed squared radius in a single nonempty block. -/
theorem block_axis (hn : ∀ i, 0 < n i) (i : ι) (r : ℝ) (hr : 0 < r) :
    ∃ x : BlockCoord n → ℝ, ∀ j, (∑ k : Fin (n j), x ⟨j,k⟩ ^ 2) =
      if j = i then r else 0 := by
  refine ⟨fun a => if a.1 = i ∧ a.2.val = 0 then Real.sqrt r else 0, ?_⟩
  intro j
  by_cases h : j = i
  · subst j
    rw [Finset.sum_eq_single (⟨0, hn i⟩ : Fin (n i))]
    · simp [Real.sq_sqrt hr.le]
    · intro k _ hk
      have hk' : k.val ≠ 0 := fun e => hk (Fin.ext e)
      simp [hk']
    · simp
  · simp [h]

structure Geometry (Y : Ω → ℝ) (R : ι → Ω → ℝ) (lam : ι → ℝ) [MetricSpace Ω] : Prop where
  pos : ∀ i, 0 < lam i
  objective : ∀ x, Y x = ∑ i, lam i * R i x
  continuous : ∀ i, Continuous (R i)
  axis : ∀ i r, 0 < r → ∃ x, ∀ j, R j x = if j = i then r else 0

variable [MetricSpace Ω]

namespace Geometry
variable (g : Geometry Y R lam)
include g

omit [MeasurableSpace Ω] in
theorem score_eq (c : ℝ) (x : Ω) :
    score Y R (multiplier lam c) x = ∑ i, max (lam i) c * R i x := by
  unfold score
  rw [g.objective, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [← add_mul, weight_eq]

omit [MeasurableSpace Ω] in
theorem continuous_score (c : ℝ) : Continuous (score Y R (multiplier lam c)) := by
  simp_rw [funext (g.score_eq c)]
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (g.continuous i)

omit [MeasurableSpace Ω] in
theorem axis_score (i : ι) (r : ℝ) (hr : 0 < r) :
    ∃ x, ∀ c, score Y R (multiplier lam c) x = max (lam i) c * r := by
  obtain ⟨x,hx⟩ := g.axis i r hr
  exact ⟨x, fun c => by simp [g.score_eq, hx, mul_ite]⟩

theorem ball_of_radius_lt (h : Quantile ν (score Y R (multiplier lam c)) B t p)
    (k : Quantile ν (score Y R (multiplier lam d)) A s p)
    (ht : 0 < t) (i : ι) (hlt : t / max (lam i) c < s / max (lam i) d) :
    ∃ x ε, 0 < ε ∧ Metric.ball x ε ⊆ symmDiff B A := by
  have hc : 0 < max (lam i) c := lt_max_of_lt_left (g.pos i)
  have hd : 0 < max (lam i) d := lt_max_of_lt_left (g.pos i)
  obtain ⟨r,hr,hr'⟩ := exists_between hlt
  obtain ⟨x,hx⟩ := g.axis_score i r ((div_pos ht hc).trans hr)
  have h1 : t < score Y R (multiplier lam c) x := by
    rw [hx, mul_comm]; exact (div_lt_iff₀ hc).mp hr
  have h2 : score Y R (multiplier lam d) x < s := by
    rw [hx, mul_comm]; exact (lt_div_iff₀ hd).mp hr'
  have ho := (isOpen_lt continuous_const (g.continuous_score c) (f := fun _ => t)).inter
    (isOpen_lt (g.continuous_score d) (continuous_const (y := s)))
  obtain ⟨ε,he,hsub⟩ := Metric.isOpen_iff.mp ho x ⟨h1,h2⟩
  refine ⟨x, ε, he, fun y hy => ?_⟩
  have hmem := hsub hy
  exact mem_symmDiff.mpr (.inr ⟨(k.level y).mpr hmem.2.le,
    fun hb => (not_le.mpr hmem.1) ((h.level y).mp hb)⟩)

variable [ν.IsOpenPosMeasure]

theorem radius_le (h : Quantile ν (score Y R (multiplier lam c)) B t p)
    (k : Quantile ν (score Y R (multiplier lam d)) A s p)
    (ht : 0 < t) (he : B =ᵐ[ν] A) (i : ι) :
    s / max (lam i) d ≤ t / max (lam i) c := by
  by_contra! hlt
  obtain ⟨x,ε,hε,hsub⟩ := g.ball_of_radius_lt h k ht i hlt
  have hpos := Metric.isOpen_ball.measure_pos ν ((Metric.nonempty_ball (x := x)).mpr hε)
  exact (lt_of_lt_of_le hpos (measure_mono hsub)).ne (measure_symmDiff_eq_zero_iff.mpr he).symm

/-- The largest axis weight pins down the threshold. The smallest pins down c. -/
theorem identify (h : Quantile ν (score Y R (multiplier lam c)) B t p)
    (k : Quantile ν (score Y R (multiplier lam d)) A s p)
    (ht : 0 < t) (hs : 0 < s) (he : B =ᵐ[ν] A)
    {lo hi : ι} (hc : c ∈ Icc (lam lo) (lam hi)) (hd : d ∈ Icc (lam lo) (lam hi)) :
    t = s ∧ c = d := by
  have rad (i : ι) : t / max (lam i) c = s / max (lam i) d :=
    le_antisymm (g.radius_le k h hs he.symm i) (g.radius_le h k ht he i)
  have hh := rad hi
  rw [max_eq_left hc.2, max_eq_left hd.2] at hh
  have e := (div_left_inj₀ (g.pos hi).ne').mp hh
  have hl := rad lo
  rw [max_eq_right hc.1, max_eq_right hd.1, ← e] at hl
  have hcd := (div_eq_div_iff (lt_of_lt_of_le (g.pos lo) hc.1).ne'
    (lt_of_lt_of_le (g.pos lo) hd.1).ne').mp hl
  exact ⟨e, mul_left_cancel₀ ht.ne' hcd.symm⟩

end Geometry

variable [Nonempty ι] [ν.IsOpenPosMeasure] {lo hi : ι}
    {sets : ℝ → Set Ω} {threshold : ℝ → ℝ} {ratios : ℝ → ι → ℝ}

/-- Injection only on the non-saturated interval. -/
theorem injOn_floor [IsFiniteMeasure ν] (g : Geometry Y R lam)
    (hy : Integrable Y ν) (hr : ∀ i, Integrable (R i) ν)
    (h : ∀ c ∈ Icc (lam lo) (lam hi),
      Candidate ν Y R lam n p c (sets c) (threshold c) (ratios c))
    (ht : ∀ c ∈ Icc (lam lo) (lam hi), 0 < threshold c) :
    InjOn (fun c => maxVarianceRatio (ratios c)) (Icc (lam lo) (lam hi)) := by
  intro c hc d hd he
  have heq := ((h c hc).same_max hy hr (h d hd) he).2
  exact (g.identify (h c hc).quantile (h d hd).quantile (ht c hc) (ht d hd) heq hc hd).2

/-- Transfer the quantile and moment fields to the continuity theorem. -/
theorem continuous_family [IsProbabilityMeasure ν] [OpensMeasurableSpace Ω]
    (g : Geometry Y R lam) (hr : ∀ i, Integrable (R i) ν)
    (hn : ∀ i, 0 < n i)
    (h : ∀ c, Candidate ν Y R lam n p c (sets c) (threshold c) (ratios c))
    (ht : ∀ c, 0 < threshold c)
    (hnul : ∀ c s, ∀ᵐ x ∂ν, score Y R (multiplier lam c) x ≠ s) :
    Continuous fun c => maxVarianceRatio (ratios c) := by
  let Q := fun c => score Y R (multiplier lam c)
  have hb (c : ℝ) : {x | Q c x ≤ threshold c} = sets c :=
    Set.ext fun x => ((h c).quantile.level x).symm
  have hc (x : Ω) : Continuous fun c => Q c x := by
    simp_rw [Q, g.score_eq]
    exact continuous_score lam (fun i => R i x)
  have hs (c : ℝ) : StrictMonoOn (cdf ν (Q c)) (Ioi 0) := by
    apply strict_cdf (g.continuous_score c)
    intro r hr'
    obtain ⟨i⟩ := ‹Nonempty ι›
    have hw : 0 < max (lam i) c := lt_max_of_lt_left (g.pos i)
    obtain ⟨x,hx⟩ := g.axis_score i _ (div_pos hr' hw)
    exact ⟨x, (hx c).trans (mul_div_cancel₀ _ hw.ne')⟩
  have hp (c : ℝ) : cdf ν (Q c) (threshold c) = p := by
    rw [cdf, hb, (h c).quantile.mass]
  refine continuous_calibration (n := n) (fun c => (g.continuous_score c).measurable)
    hc hnul hs ht hp hr ?_
  intro c i
  change ratios c i = (∫ x, {x | Q c x ≤ threshold c}.indicator (R i) x ∂ν) / _
  rw [hb, integral_indicator (h c).quantile.measurable, mul_comm (n i : ℝ), ← div_div]
  change ratios c i = mean ν p (sets c) (R i) / (n i : ℝ)
  rw [(h c).moment, mul_div_cancel_left₀ _ (Nat.cast_pos.mpr (hn i)).ne']

/-- For distinct extreme eigenvalues the weak endpoint comparison suffices. -/
theorem strictAnti_floor [IsProbabilityMeasure ν] [OpensMeasurableSpace Ω]
    (g : Geometry Y R lam) (hy : Integrable Y ν) (hr : ∀ i, Integrable (R i) ν)
    (hn : ∀ i, 0 < n i)
    (h : ∀ c, Candidate ν Y R lam n p c (sets c) (threshold c) (ratios c))
    (ht : ∀ c, 0 < threshold c)
    (hnul : ∀ c s, ∀ᵐ x ∂ν, score Y R (multiplier lam c) x ≠ s)
    (hab : lam lo < lam hi)
    (hend : maxVarianceRatio (ratios (lam hi)) ≤ maxVarianceRatio (ratios (lam lo))) :
    StrictAntiOn (fun c => maxVarianceRatio (ratios c)) (Icc (lam lo) (lam hi)) :=
  ContinuousOn.strictAntiOn_of_injOn_Icc hab.le hend
    (continuous_family g hr hn h ht hnul).continuousOn
    (injOn_floor g hy hr (fun c _ => h c) (fun c _ => ht c))

end Rerandomization.Calibration
