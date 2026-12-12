module

public import Rerandomization.JointIntegralDerivatives
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Rerandomization.Gaussian.Joint
open MomentBoundary

-- Adapted from HGM.Normal.reverse_threshold, HGM/Regularity.lean,
-- revision 65dc5d817e2fa6b9b1ae8c17e81504addcf68b7f.
private lemma reverse_threshold {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {U : Ω → ℝ} {E : ℝ → Set Ω} {B : Set Ω}
    {H : ℝ → ℝ} {a d : ℝ} (ha : a ≠ 0)
    (he : ∀ t w, w ∈ E t ↔ U w ≤ t ∧ w ∈ B)
    (hm : ∀ t, MeasurableSet (E t)) (hi : ∀ t, IntegrableOn U (E t) μ)
    (eq : ∀ t, H t = ∫ w in E t, U w ∂μ)
    (hc : ContinuousAt (fun t => μ.real (E t)) a) (hd : HasDerivAt H d a) :
    HasDerivAt (fun t => μ.real (E t)) (d / a) a := by
  let P := fun t => μ.real (E t)
  let J := fun t => t * P t - H t
  have lower (t u : ℝ) : t * P u - H u ≤ J t := by
    have rep (v) : t * P v - H v = ∫ w, (E v).indicator (fun w => t - U w) w ∂μ := by
      rw [integral_indicator (hm v), integral_sub (integrable_const _) (hi v),
        setIntegral_const, eq, smul_eq_mul, mul_comm t]
    have it (v) := (integrable_indicator_iff (hm v)).mpr
      ((integrable_const t).sub (hi v))
    unfold J
    rw [rep, rep]
    apply integral_mono (it u) (it t)
    intro w
    by_cases hu : w ∈ E u <;> by_cases ht : w ∈ E t <;> simp [hu,ht]
    · exact le_of_not_ge fun h => ht ((he t w).mpr ⟨h,((he u w).mp hu).2⟩)
    · exact ((he t w).mp ht).1
  have hj : HasDerivAt J (P a) a := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hp : Tendsto P (𝓝[≠] a) (𝓝 (P a)) := hc.mono_left nhdsWithin_le_nhds
    have hmin := (tendsto_const_nhds (x := P a) (f := 𝓝[≠] a)).min hp
    have hmax := (tendsto_const_nhds (x := P a) (f := 𝓝[≠] a)).max hp
    rw [min_self] at hmin
    rw [max_self] at hmax
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin hmax
    all_goals
      filter_upwards [self_mem_nhdsWithin] with t ht
      have h₁ : (t-a)*P a ≤ J t - J a := by unfold J; linarith [show t * P a - H a ≤ t * P t - H t from lower t a]
      have h₂ : J t - J a ≤ (t-a)*P t := by unfold J; linarith [show a * P t - H t ≤ a * P a - H a from lower a t]
      rw [slope_def_field]
      rcases lt_or_gt_of_ne (show t ≠ a from ht) with h|h
    · exact (min_le_right _ _).trans ((le_div_iff_of_neg (sub_neg.mpr h)).mpr (by linarith))
    · exact (min_le_left _ _).trans ((le_div_iff₀ (sub_pos.mpr h)).mpr (by linarith))
    · exact ((div_le_iff_of_neg (sub_neg.mpr h)).mpr (by linarith)).trans (le_max_left _ _)
    · exact ((div_le_iff₀ (sub_pos.mpr h)).mpr (by linarith)).trans (le_max_right _ _)
  have h := (hj.add hd).div (hasDerivAt_id' a) ha
  have e : ((P a + d) * a - (J a + H a) * 1) / a^2 = d/a := by
    unfold J; field_simp; ring
  simp only [Pi.add_apply,e] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds ha] with t ht
  simp [J, P, mul_div_cancel_left₀ _ ht]


private theorem active_cont {m : ℕ} (hm : 1 ≤ m)
    {u v : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hu : Continuous u) (hv : Continuous v)
    (hne : u p ≠ v p) (hz : u p ≠ 0) :
    ContinuousAt (fun r => active m (u r) (v r)) p := by
  rcases lt_or_gt_of_ne hne with h | h
  · rcases lt_or_gt_of_ne hz with h0 | h0
    · apply continuousAt_const (y := (0:ℝ)) |>.congr
      filter_upwards [hu.continuousAt.eventually_lt continuousAt_const h0] with r hr
      simp [active, hr.not_gt]
    · have hq := (continuousOn_q hm).continuousAt (Ici_mem_nhds h0)
      apply (hq.comp (x := p) hu.continuousAt).congr
      filter_upwards [continuousAt_const.eventually_lt hu.continuousAt h0,
        hu.continuousAt.eventually_lt hv.continuousAt h] with r h1 h2
      simp [active, h1, h2]
  · apply continuousAt_const (y := (0:ℝ)) |>.congr
    filter_upwards [hv.continuousAt.eventually_lt hu.continuousAt h] with r hr
    simp [active, hr.not_gt]

private theorem active_integral_cont {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {m : ℕ} (hm : 1 ≤ m)
    {u v : ℝ × ℝ → Ω → ℝ} {p : ℝ × ℝ}
    (mu : ∀ r, Measurable (u r)) (mv : ∀ r, Measurable (v r))
    (hu : ∀ z, Continuous fun r => u r z) (hv : ∀ z, Continuous fun r => v r z)
    (hn : ∀ᵐ z ∂μ, u p z ≠ v p z ∧ u p z ≠ 0) :
    ContinuousAt (fun r => ∫ z, active m (u r z) (v r z) ∂μ) p := by
  refine continuousAt_of_dominated (bound := fun _ => qBound m)
    (.of_forall fun r => (integrable_active hm (mu r) (mv r)).1)
    (.of_forall fun r => .of_forall fun z => ?_) (integrable_const _) ?_
  · unfold active
    split
    · next h => exact norm_q_le hm h.1.le
    · rw [norm_zero]
      exact qBound_nonneg m
  · filter_upwards [hn] with z hz
    exact active_cont hm (hu z) (hv z) hz.1 hz.2

variable {ι : Type} [Fintype ι] {n : ι → ℕ} {w : ι → ℝ} {x y : ℝ}

private theorem continuous_mass {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {U : Ω → ℝ} {B : Set Ω} (h : Measurable U)
    (hn : ∀ t, ∀ᵐ z ∂μ, U z ≠ t) :
    Continuous fun t => μ.real ({z | U z ≤ t} ∩ B) := by
  have hc := Calibration.continuous_truncated (μ := μ.restrict B) (Q := fun _ => U)
    (fun _ => h) (fun _ => continuous_const) continuous_id'
    (fun t => ae_restrict_of_ae (hn t)) (integrable_const (1:ℝ))
  refine hc.congr fun t => ?_
  change (∫ z in B, {z | U z ≤ t}.indicator (1 : Ω → ℝ) z ∂μ) = _
  rw [integral_indicator_one (measurableSet_le h measurable_const), measureReal_def,
    Measure.restrict_apply (measurableSet_le h measurable_const)]
  rfl

variable [Nonempty ι] (hn : ∀ i, 0 < n i) (hw : ∀ i, 0 < w i)

include hn in
theorem F_x (hx : 0 < x) (hg : ∀ i, HasDerivAt (fun t => G n w i t y) (T n w i x y) x) :
    HasDerivAt (fun t => F n w t y) ((∑ i, T n w i x y) / x) x := by
  refine reverse_threshold (μ := law n) (U := X n) (E := fun t => A n w t y)
    (B := {z | form n w z ≤ y}) (H := fun t => ∑ i, G n w i t y)
    hx.ne' (fun _ _ => Iff.rfl) (fun t => measurable_A n w t y) ?_ ?_ ?_
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hg i)
  · exact fun _ => integrable_finsetSum _ fun i _ => (integrable_block i).integrableOn
  · exact fun _ => (integral_finsetSum _ fun i _ => (integrable_block i).integrableOn).symm
  · have hnul (t : ℝ) : ∀ᵐ z ∂law n, X n z ≠ t := by
      simpa [X, form] using form_null hn (w := fun _ => 1) (fun _ => one_pos) t
    exact (continuous_mass (B := {z | form n w z ≤ y})
      (continuous_X n).measurable hnul).continuousAt

include hn hw in
theorem F_y (hy : 0 < y) (hg : ∀ i, HasDerivAt (G n w i x) (S n w i x y) y) :
    HasDerivAt (F n w x) ((∑ i, w i * S n w i x y) / y) y := by
  have hi (t : ℝ) (i : ι) : Integrable (fun z => w i * block n i z)
      ((law n).restrict (A n w x t)) := (integrable_block i).integrableOn.const_mul _
  refine reverse_threshold (μ := law n) (U := form n w) (E := A n w x)
    (B := {z | X n z ≤ x}) (H := fun t => ∑ i, w i * G n w i x t)
    hy.ne' (fun _ _ => and_comm) (measurable_A n w x) ?_ ?_ ?_
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hg i).const_mul _)
  · exact fun t => integrable_finsetSum _ fun i _ => hi t i
  · intro t
    unfold form G
    rw [integral_finsetSum _ (fun i _ => hi t i)]
    simp_rw [integral_const_mul]
  · have hc := continuous_mass (B := {z | X n z ≤ x})
      (continuous_Y n w).measurable (form_null hn hw)
    apply hc.continuousAt.congr
    exact Eventually.of_forall fun t => congrArg (law n).real
      (inter_comm {z | form n w z ≤ t} {z | X n z ≤ x})

variable [DecidableEq ι]

structure RegularOn (n : ι → ℕ) (w : ι → ℝ) (U : Set (ℝ × ℝ)) : Prop where
  moments : ∀ p ∈ U, ∀ i, Partials n w i p.1 p.2
  fx : ∀ p ∈ U, HasDerivAt (fun t => F n w t p.2) ((∑ i, T n w i p.1 p.2) / p.1) p.1
  fy : ∀ p ∈ U, HasDerivAt (F n w p.1) ((∑ i, w i * S n w i p.1 p.2) / p.2) p.2
  ct : ∀ i, ContinuousOn (fun p => T n w i p.1 p.2) U
  cs : ∀ i, ContinuousOn (fun p => S n w i p.1 p.2) U
  cx : ContinuousOn (fun p => deriv (fun t => F n w t p.2) p.1) U
  cy : ContinuousOn (fun p => deriv (F n w p.1) p.2) U

include hn hw in
private theorem regularOn_of_ae {U : Set (ℝ × ℝ)}
    (hU : ∀ p ∈ U, 0 < p.1 ∧ 0 < p.2)
    (hr : ∀ p ∈ U, ∀ i, ∀ᵐ z ∂law n,
      a n i p.1 z ≠ b n w i p.2 z ∧ a n i p.1 z ≠ 0 ∧ b n w i p.2 z ≠ 0) :
    RegularOn n w U := by
  have h (p) (hp : p ∈ U) (i) := partials_of_regular (hn i) (hw i) (hr p hp i)
  have fx (p) (hp : p ∈ U) := F_x hn (hU p hp).1 (fun i => (h p hp i).gx)
  have fy (p) (hp : p ∈ U) := F_y hn hw (hU p hp).2 (fun i => (h p hp i).gy)
  have ct (i) : ContinuousOn (fun p => T n w i p.1 p.2) U := by
    refine ContinuousOn.congr (f := fun p => ∫ z,
      active (n i) (a n i p.1 z) (b n w i p.2 z) ∂law n) ?_ (fun p hp => (h p hp i).T_eq)
    intro p hp
    exact (active_integral_cont (hn i) (u := fun r => a n i r.1)
      (v := fun r => b n w i r.2)
      (fun _ => (continuous_a _ _ _).measurable) (fun _ => (continuous_b _ _ _ _).measurable)
      (fun _ => continuous_fst.sub continuous_const)
      (fun _ => (continuous_snd.sub continuous_const).div_const _)
      ((hr p hp i).mono fun _ he => ⟨he.1, he.2.1⟩)).continuousWithinAt
  have cs (i) : ContinuousOn (fun p => S n w i p.1 p.2) U := by
    refine ContinuousOn.congr (f := fun p => (∫ z,
      active (n i) (b n w i p.2 z) (a n i p.1 z) ∂law n) / w i) ?_ (fun p hp => (h p hp i).S_eq)
    intro p hp
    exact ((active_integral_cont (hn i) (u := fun r => b n w i r.2)
      (v := fun r => a n i r.1)
      (fun _ => (continuous_b _ _ _ _).measurable) (fun _ => (continuous_a _ _ _).measurable)
      (fun _ => (continuous_snd.sub continuous_const).div_const _)
      (fun _ => continuous_fst.sub continuous_const)
      ((hr p hp i).mono fun _ he => ⟨he.1.symm, he.2.2⟩)).div_const (w i)).continuousWithinAt
  refine ⟨h, fx, fy, ct, cs, ?_, ?_⟩
  · exact ((continuousOn_finsetSum Finset.univ fun i _ => ct i).div
      continuous_fst.continuousOn (fun p hp => (hU p hp).1.ne')).congr
        fun p hp => (fx p hp).deriv
  · exact ((continuousOn_finsetSum Finset.univ fun i _ =>
      (continuousOn_const (c := w i)).mul (cs i)).div continuous_snd.continuousOn
        (fun p hp => (hU p hp).2.ne')).congr fun p hp => (fy p hp).deriv

include hn hw in
/-- Every positive pair, including the eigenvalue rays. -/
theorem quadrant_partials [Nontrivial ι] (hinj : Function.Injective w) :
    RegularOn n w (Ioi 0 ×ˢ Ioi 0) :=
  regularOn_of_ae hn hw (fun _ hp => hp)
    (fun p _ i => regular_ae hn hw hinj i p.1 p.2)

include hn hw in
theorem one_partials_on [Subsingleton ι] (i : ι) :
    RegularOn n w {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.2 ≠ w i * p.1} := by
  refine regularOn_of_ae hn hw (fun _ hp => ⟨hp.1, hp.2.1⟩) ?_
  intro p hp j
  obtain rfl := Subsingleton.elim i j
  exact one_regular_ae (n := n) (w := w) (hw _) hp.1 hp.2.1 hp.2.2

include hn hw in
theorem one_sides [Subsingleton ι] (i : ι) :
    RegularOn n w {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.2 < w i * p.1} ∧
    RegularOn n w {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ w i * p.1 < p.2} := by
  have mono {U V : Set (ℝ × ℝ)} (h : RegularOn n w U) (hs : V ⊆ U) : RegularOn n w V :=
    ⟨fun p hp => h.moments p (hs hp), fun p hp => h.fx p (hs hp), fun p hp => h.fy p (hs hp),
      fun j => (h.ct j).mono hs, fun j => (h.cs j).mono hs, h.cx.mono hs, h.cy.mono hs⟩
  exact ⟨mono (one_partials_on hn hw i) (fun _ hp => ⟨hp.1, hp.2.1, hp.2.2.ne⟩),
    mono (one_partials_on hn hw i) (fun _ hp => ⟨hp.1, hp.2.1, hp.2.2.ne'⟩)⟩

end Rerandomization.Gaussian.Joint
