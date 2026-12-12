module

public import Rerandomization.MomentCovariance
import all Rerandomization.MomentCovariance
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.Order.IntermediateValue

public section
open MeasureTheory Set Filter Topology
noncomputable section

namespace Rerandomization.Calibration

variable {ι : Type} [Fintype ι] [Nonempty ι]

theorem continuous_max {v : ℝ → ι → ℝ} (hv : ∀ i, Continuous fun c => v c i) :
    Continuous fun c => maxVarianceRatio (v c) := by
  unfold maxVarianceRatio
  exact Continuous.finset_sup'_apply (f := fun i c => v c i) Finset.univ_nonempty (fun i _ => hv i)

variable {a b τ : ℝ} {M : ℝ → ℝ}

/-- Closed endpoints, including the singleton interval. -/
theorem exists_floor (hab : a ≤ b) (hM : ContinuousOn M (Icc a b))
    (hτ : τ ∈ Icc (M b) (M a)) : ∃ c ∈ Icc a b, M c = τ :=
  intermediate_value_Icc' hab hM hτ

theorem exists_interior (hab : a < b) (hM : ContinuousOn M (Icc a b))
    (hτ : τ ∈ Ioo (M b) (M a)) : ∃ c ∈ Ioo a b, M c = τ :=
  intermediate_value_Ioo' hab.le hM hτ

theorem singleton_range : (∃ c ∈ Icc a a, M c = τ) ↔ M a = τ := by simp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Q : ℝ → Ω → ℝ} {t : ℝ → ℝ} {p : ℝ}

/-- Both uses of dominated convergence: a fixed threshold with R = 1
and a moving quantile with R equal to the block squared radius. -/
theorem continuous_truncated
    (hmeas : ∀ c, Measurable (Q c)) (hc : ∀ w, Continuous fun c => Q c w)
    (ht : Continuous t) (hn : ∀ c, ∀ᵐ w ∂μ, Q c w ≠ t c)
    {R : Ω → ℝ} (hr : Integrable R μ) :
    Continuous fun c => ∫ w, {w | Q c w ≤ t c}.indicator R w ∂μ := by
  apply continuous_iff_continuousAt.mpr
  intro c
  refine continuousAt_of_dominated (bound := fun w => ‖R w‖)
    (.of_forall fun d => (hr.indicator (measurableSet_le (hmeas d) measurable_const)).1)
    (.of_forall fun d => .of_forall fun w => ?_) hr.norm ?_
  · simp only [Set.indicator, mem_ofPred_eq]
    split <;> simp
  filter_upwards [hn c] with w hw
  rcases lt_or_gt_of_ne hw with h | h
  · apply continuousAt_const (y := R w) |>.congr
    filter_upwards [((hc w).continuousAt.eventually_lt ht.continuousAt h)] with d hd
    exact (indicator_of_mem hd.le R).symm
  · apply continuousAt_const (y := (0:ℝ)) |>.congr
    filter_upwards [ht.continuousAt.eventually_lt (hc w).continuousAt h] with d hd
    exact (indicator_of_notMem (not_le.mpr hd) R).symm

@[expose] def cdf (μ : Measure Ω) (q : Ω → ℝ) (s : ℝ) := μ.real {w | q w ≤ s}

variable [IsProbabilityMeasure μ]

theorem continuous_cdf (hmeas : ∀ c, Measurable (Q c))
    (hc : ∀ w, Continuous fun c => Q c w)
    (hn : ∀ c, ∀ᵐ w ∂μ, Q c w ≠ t c) (ht : Continuous t) :
    Continuous fun c => cdf μ (Q c) (t c) := by
  have h := continuous_truncated hmeas hc ht hn (integrable_const (μ := μ) (1:ℝ))
  simp only [cdf]
  convert h using 1
  exact funext fun c => (integral_indicator_one (measurableSet_le (hmeas c) measurable_const)).symm

/-- Bracket each positive quantile by fixed thresholds. -/
theorem continuous_quantile {F : ℝ → ℝ → ℝ}
    (hc : ∀ s, Continuous fun c => F c s)
    (hs : ∀ c, StrictMonoOn (F c) (Ioi 0))
    (ht : ∀ c, 0 < t c) (hp : ∀ c, F c (t c) = p) : Continuous t := by
  refine continuous_iff_continuousAt.mpr fun c => tendsto_order.mpr ⟨?_, ?_⟩
  · intro s h
    by_cases h0 : 0 < s
    · have hlt : F c s < p := (hs c h0 (ht c) h).trans_eq (hp c)
      filter_upwards [(hc s).continuousAt.eventually (gt_mem_nhds hlt)] with d hd
      exact (hs d).lt_iff_lt h0 (ht d) |>.mp (lt_of_lt_of_eq hd (hp d).symm)
    exact .of_forall fun d => lt_of_le_of_lt (le_of_not_gt h0) (ht d)
  · intro s h
    have h0 := (ht c).trans h
    have hlt : p < F c s := (hp c).symm.trans_lt (hs c (ht c) h0 h)
    filter_upwards [(hc s).continuousAt.eventually (lt_mem_nhds hlt)] with d hd
    exact (hs d).lt_iff_lt (ht d) h0 |>.mp ((hp d).trans_lt hd)

theorem continuous_ratio (hmeas : ∀ c, Measurable (Q c))
    (hc : ∀ w, Continuous fun c => Q c w)
    (hn : ∀ c s, ∀ᵐ w ∂μ, Q c w ≠ s)
    (hs : ∀ c, StrictMonoOn (cdf μ (Q c)) (Ioi 0))
    (ht : ∀ c, 0 < t c) (hp : ∀ c, cdf μ (Q c) (t c) = p)
    {R : Ω → ℝ} (hr : Integrable R μ) (n : ℕ) :
    Continuous fun c => (∫ w, {w | Q c w ≤ t c}.indicator R w ∂μ) / (n * p) := by
  have h := continuous_quantile (F := fun c => cdf μ (Q c))
    (fun s => continuous_cdf hmeas hc (fun c => hn c s) continuous_const) hs ht hp
  exact (continuous_truncated hmeas hc h (fun c => hn c (t c)) hr).div_const _

theorem quantile_exists {q : Ω → ℝ} (hmeas : Measurable q)
    (hq : ∀ᵐ w ∂μ, 0 ≤ q w) (hn : ∀ s, ∀ᵐ w ∂μ, q w ≠ s)
    (hp : p ∈ Ioo (0:ℝ) 1) : ∃ s > 0, cdf μ q s = p := by
  have hc : Continuous (cdf μ q) :=
    continuous_cdf (Q := fun _ => q) (fun _ => hmeas) (fun _ => continuous_const)
      (fun s => hn s) continuous_id
  have hz : cdf μ q 0 = 0 := by
    apply (measureReal_eq_zero_iff (measure_ne_top μ _)).mpr
    suffices h : ∀ᵐ w ∂μ, ¬ q w ≤ 0 by simpa using ae_iff.mp h
    filter_upwards [hq, hn 0] with w hw hw'
    exact not_le.mpr (lt_of_le_of_ne hw (Ne.symm hw'))
  have htop : Tendsto (cdf μ q) atTop (𝓝 1) := by
    have hm : Monotone fun s : ℝ => {w | q w ≤ s} :=
      fun _ _ h _ hw => le_trans hw h
    have hu : (⋃ s : ℝ, {w | q w ≤ s}) = univ :=
      eq_univ_of_forall fun w => mem_iUnion.mpr ⟨q w, show q w ≤ q w from le_rfl⟩
    have h := tendsto_measure_iUnion_atTop (μ := μ) hm
    rw [hu, measure_univ] at h
    unfold cdf
    simpa [cdf, Measure.real, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h
  obtain ⟨s, hs, hsp⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (htop.eventually (lt_mem_nhds hp.2))).exists
  obtain ⟨u, hu, he⟩ := intermediate_value_Ioo hs.le hc.continuousOn
    (show p ∈ Ioo (cdf μ q 0) (cdf μ q s) from ⟨hz.trans_lt hp.1, hsp⟩)
  exact ⟨u, hu.1, he⟩

omit [IsProbabilityMeasure μ] in
/-- Split off a single independent atomless block radius. -/
theorem level_null {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {g : Ω → ℝ} (hg : Measurable g) {w : ℝ} (hw : 0 < w) (s : ℝ) :
    ∀ᵐ z ∂μ.prod ν, g z.1 + w * z.2 ≠ s := by
  apply (Measure.ae_prod_iff_ae_ae (p := fun z : Ω × ℝ => g z.1 + w * z.2 ≠ s) (measurableSet_eq_fun
    ((hg.comp measurable_fst).add (measurable_const.mul measurable_snd)) measurable_const).compl).mpr
  refine .of_forall fun x => ?_
  filter_upwards [ν.ae_ne ((s - g x) / w)] with y hy
  intro he
  apply hy
  rw [eq_div_iff hw.ne', mul_comm]
  exact eq_sub_of_add_eq (by rw [add_comm]; exact he)

/-- Every open shell contains a point on an axis and has positive mass
under a full-support law. -/
theorem strict_cdf [TopologicalSpace Ω] [OpensMeasurableSpace Ω] [μ.IsOpenPosMeasure]
    {q : Ω → ℝ} (hq : Continuous q) (axis : ∀ s > 0, ∃ w, q w = s) :
    StrictMonoOn (cdf μ q) (Ioi 0) := by
  intro x hx y _ hxy
  obtain ⟨s, hxs, hsy⟩ := exists_between hxy
  obtain ⟨w, hw⟩ := axis s (lt_trans hx hxs)
  have ho : IsOpen (q ⁻¹' Ioo x y) := isOpen_Ioo.preimage hq
  have hpos := ho.measure_pos μ ⟨w, show q w ∈ Ioo x y by rw [hw]; exact ⟨hxs, hsy⟩⟩
  have hsub : {w | q w ≤ x} ⊆ {w | q w ≤ y} := fun _ hw => le_trans hw hxy.le
  unfold cdf
  rw [← sub_pos, ← measureReal_sdiff hsub (measurableSet_le hq.measurable measurable_const)]
  apply lt_of_lt_of_le (ENNReal.toReal_pos hpos.ne' (measure_ne_top μ _))
  exact measureReal_mono (μ := μ) (s₁ := q ⁻¹' Ioo x y)
    (fun _ h => ⟨h.2.le, not_le.mpr h.1⟩)

omit [Nonempty ι] in
/-- Pointwise continuity across all eigenvalue knots. -/
theorem continuous_score (lam R : ι → ℝ) :
    Continuous fun c => ∑ i, max (lam i) c * R i := by
  exact continuous_finsetSum _ fun i _ =>
    (continuous_const.max continuous_id).mul continuous_const

/-- Assemble the analytic steps at a chosen family of p-quantiles. -/
theorem continuous_calibration {n : ι → ℕ} {R : ι → Ω → ℝ}
    (hmeas : ∀ c, Measurable (Q c)) (hc : ∀ w, Continuous fun c => Q c w)
    (hn : ∀ c s, ∀ᵐ w ∂μ, Q c w ≠ s)
    (hs : ∀ c, StrictMonoOn (cdf μ (Q c)) (Ioi 0))
    (ht : ∀ c, 0 < t c) (hp : ∀ c, cdf μ (Q c) (t c) = p)
    (hr : ∀ i, Integrable (R i) μ) {v : ℝ → ι → ℝ}
    (hv : ∀ c i, v c i = (∫ w, {w | Q c w ≤ t c}.indicator (R i) w ∂μ) / (n i * p)) :
    Continuous fun c => maxVarianceRatio (v c) := by
  apply continuous_max
  intro i
  simp_rw [hv]
  exact continuous_ratio hmeas hc hn hs ht hp (hr i) (n i)

/-- The floor family, with M defined through the normalized block integrals.
Only the two endpoint values enter the intermediate value argument. -/
theorem floor_solution [TopologicalSpace Ω] [OpensMeasurableSpace Ω] [μ.IsOpenPosMeasure]
    {lam : ι → ℝ} {n : ι → ℕ} {R : ι → Ω → ℝ}
    (hQ : ∀ c w, Q c w = ∑ i, max (lam i) c * R i w)
    (hq : ∀ c, Continuous (Q c)) (axis : ∀ c s, 0 < s → ∃ w, Q c w = s)
    (hn : ∀ c s, ∀ᵐ w ∂μ, Q c w ≠ s)
    (ht : ∀ c, 0 < t c) (hp : ∀ c, cdf μ (Q c) (t c) = p)
    (hr : ∀ i, Integrable (R i) μ) {v : ℝ → ι → ℝ}
    (hv : ∀ c i, v c i = (∫ w, {w | Q c w ≤ t c}.indicator (R i) w ∂μ) / (n i * p))
    (hM : ∀ c, M c = maxVarianceRatio (v c))
    (hab : a < b) (hτ : τ ∈ Ioo (M b) (M a)) : ∃ c ∈ Ioo a b, M c = τ := by
  have hc (w : Ω) : Continuous fun c => Q c w := by
    simp_rw [hQ]
    exact continuous_score lam (fun i => R i w)
  have hcont := continuous_calibration (fun c => (hq c).measurable) hc hn
    (fun c => strict_cdf (hq c) (axis c)) ht hp hr hv
  exact exists_interior hab ((funext hM).symm ▸ hcont : Continuous M).continuousOn hτ

end Rerandomization.Calibration
