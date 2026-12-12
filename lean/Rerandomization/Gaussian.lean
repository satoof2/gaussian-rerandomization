module

public import Rerandomization.Order
public import Rerandomization.Continuity
public import Rerandomization.Uniqueness
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical
namespace Rerandomization.Gaussian
open Ellipsoid

abbrev standard := gaussianReal 0 1

theorem atomless : NullSingletonClass standard :=
  nullSingletonClass_gaussianReal one_ne_zero

theorem full_support : standard.IsOpenPosMeasure :=
  (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure

attribute [local instance] atomless full_support

theorem interval_pos {a b : ℝ} (h : a < b) : 0 < standard (Ioo a b) :=
  isOpen_Ioo.measure_pos _ (nonempty_Ioo.mpr h)

theorem neg_preserving : MeasurePreserving (fun r : ℝ => -r) standard standard :=
  ⟨measurable_neg, by simp [standard, gaussianReal_map_neg]⟩

theorem square_integrable : Integrable (fun r : ℝ => r ^ 2) standard :=
  (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq

variable {ι : Type} [Fintype ι]

abbrev law (n : ι → ℕ) := iid standard (BlockCoord n)

theorem product_support : (iid standard ι).IsOpenPosMeasure := inferInstance

theorem open_pos {U : Set (ι → ℝ)} (hu : IsOpen U) (hne : U.Nonempty) :
    0 < iid standard ι U := hu.measure_pos _ hne

theorem signs (s : ι → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    MeasurePreserving (fun x i => s i * x i) (iid standard ι) (iid standard ι) :=
  sign_preserving standard s hs neg_preserving

theorem coord_sq (i : ι) : Integrable (fun x : ι → ℝ => x i ^ 2) (iid standard ι) :=
  ((measurePreserving_eval (fun _ : ι => standard) i).integrable_comp
    square_integrable.aestronglyMeasurable).mpr square_integrable

theorem continuous_Q (w : ι → ℝ) : Continuous (Q w) := by
  unfold Q
  fun_prop

theorem integrable_Q (w : ι → ℝ) : Integrable (Q w) (iid standard ι) :=
  integrable_finsetSum _ fun i _ => (coord_sq i).const_mul (w i)

theorem integrable_sq_cut (w : ι → ℝ) (t : ℝ) (i : ι) :
    Integrable (sq w t i) (iid standard ι) := by
  have hm := measurableSet_le (continuous_Q w).measurable (measurable_const (a := t))
  convert (coord_sq i).indicator hm using 1
  funext x
  simp [Ellipsoid.sq, Set.indicator]

variable {n : ι → ℕ}

def block (n : ι → ℕ) (i : ι) (x : BlockCoord n → ℝ) : ℝ :=
  ∑ j : Fin (n i), x ⟨i,j⟩ ^ 2

omit [Fintype ι] in
theorem even (i : ι) (x : BlockCoord n → ℝ) : block n i (-x) = block n i x := by
  simp [block]

omit [Fintype ι] in
theorem continuous_block (i : ι) : Continuous (block n i) := by
  unfold block
  fun_prop

theorem integrable_block (i : ι) : Integrable (block n i) (law n) :=
  integrable_finsetSum _ fun j _ => coord_sq (⟨i,j⟩ : BlockCoord n)

def form (n : ι → ℕ) (w : ι → ℝ) (x : BlockCoord n → ℝ) :=
  ∑ i, w i * block n i x

theorem form_eq (w : ι → ℝ) :
    form n w = Q (fun a : BlockCoord n => w a.1) := by
  funext x
  unfold form Q block
  rw [Fintype.sum_sigma]
  simp only [Finset.mul_sum]

theorem integrable_form (w : ι → ℝ) : Integrable (form n w) (law n) := by
  rw [form_eq]
  exact integrable_Q _

theorem integrable_cut (w : ι → ℝ) (t : ℝ) (i : ι) :
    IntegrableOn (block n i) {x | form n w x ≤ t} (law n) :=
  (integrable_block i).integrableOn

abbrev squared := standard.map (fun x : ℝ => x ^ 2)

theorem square_atomless : NullSingletonClass squared := by
  constructor
  intro t
  rw [squared, Measure.map_apply (by fun_prop) (measurableSet_singleton t)]
  apply measure_mono_null (t := {Real.sqrt t, -Real.sqrt t})
  · intro x hx
    change x ^ 2 = t at hx
    rw [← hx, Real.sqrt_sq_eq_abs]
    rcases le_total 0 x with h | h
    · simp [abs_of_nonneg h]
    · simp [abs_of_nonpos h]
  · exact ((Set.finite_singleton _).insert _).measure_zero _

attribute [local instance] square_atomless

/-- Split off one positive coefficient. No other coefficient needs to be positive. -/
theorem level_null (w : ι → ℝ) (i : ι) (hi : 0 < w i) (t : ℝ) :
    ∀ᵐ x ∂iid standard ι, Q w x ≠ t := by
  let P := fun j => j ≠ i
  let k : {j // ¬ P j} := ⟨i, not_not.mpr rfl⟩
  let g := Q (fun j : Subtype P => w j.val)
  have hs : MeasurePreserving (fun x : ℝ => x ^ 2) standard squared :=
    (show Measurable (fun x : ℝ => x ^ 2) by fun_prop).measurePreserving standard
  let _ : IsProbabilityMeasure squared := Measure.isProbabilityMeasure_map_iff hs.measurable.aemeasurable |>.mpr inferInstance
  have hsplit := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => standard) P
  have he := measurePreserving_eval (fun _ : {j // ¬ P j} => standard) k
  have hmap := ((MeasurePreserving.id (iid standard (Subtype P))).prod (hs.comp he)).comp hsplit
  have hn := Calibration.level_null (μ := iid standard (Subtype P)) (ν := squared)
    (g := g) (continuous_Q _).measurable hi t
  rw [← hmap.map_eq] at hn
  filter_upwards [ae_of_ae_map hmap.measurable.aemeasurable hn] with x hx
  change g (fun j => x j.val) + w i * x i ^ 2 ≠ t at hx
  unfold Q
  rw [← Fintype.sum_subtype_add_sum_subtype P (fun j => w j * x j ^ 2)]
  rw [Fintype.sum_eq_single k]
  · exact hx
  · intro j hj
    exact (hj (Subtype.ext (not_not.mp j.property))).elim

variable {w : ι → ℝ} {t p : ℝ}

theorem coord_order {a b : ι} (ha : 0 < w a) (hw : w a < w b) (ht : 0 < t) :
    moment standard w t b < moment standard w t a :=
  moment_strict standard ha hw ht (integrable_sq_cut w t)

theorem form_null [Nonempty ι] (hn : ∀ i, 0 < n i) (hw : ∀ i, 0 < w i) (s : ℝ) :
    ∀ᵐ x ∂law n, form n w x ≠ s := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  rw [form_eq]
  exact level_null _ ⟨i, 0, hn i⟩ (hw i) s

theorem quantile [Nonempty ι] (hn : ∀ i, 0 < n i) (hw : ∀ i, 0 < w i)
    (hp : p ∈ Ioo (0:ℝ) 1) : ∃ s > 0, Calibration.cdf (law n) (form n w) s = p := by
  refine Calibration.quantile_exists ?_ ?_ (form_null hn hw) hp
  · rw [form_eq]
    exact (continuous_Q _).measurable
  · exact .of_forall fun x => Finset.sum_nonneg fun i _ =>
      mul_nonneg (hw i).le (Finset.sum_nonneg fun _ _ => sq_nonneg _)

def truncated (n : ι → ℕ) (w : ι → ℝ) (t : ℝ) (i : ι) :=
  ∫ x in {x | form n w x ≤ t}, block n i x ∂law n

theorem truncated_eq (w : ι → ℝ) (t : ℝ) (a : BlockCoord n) :
    truncated n w t a.1 =
      (n a.1 : ℝ) * moment standard (fun j : BlockCoord n => w j.1) t a := by
  let W := fun j : BlockCoord n => w j.1
  have hm := measurableSet_le (continuous_Q W).measurable (measurable_const (a := t))
  have eq (j : Fin (n a.1)) :
      (∫ x in {x | Q W x ≤ t}, x ⟨a.1,j⟩ ^ 2 ∂law n) = moment standard W t a := by
    rw [← integral_indicator hm, ← equal_weight standard (a := ⟨a.1,j⟩) (b := a) (w := W) t rfl]
    unfold Ellipsoid.moment
    apply integral_congr_ae
    filter_upwards with x
    simp [indicator, Ellipsoid.sq]
  unfold truncated block
  rw [form_eq, integral_finsetSum _ (fun j _ => (coord_sq (⟨a.1,j⟩ : BlockCoord n)).integrableOn)]
  change (∑ j : Fin (n a.1), ∫ x in {x | Q W x ≤ t}, x ⟨a.1,j⟩ ^ 2 ∂law n) = _
  simp_rw [eq]
  simp [nsmul_eq_mul, W]

theorem ratio_order (hn : ∀ i, 0 < n i) (hp : 0 < p) (ht : 0 < t)
    (hw : ∀ i, 0 < w i) (i j : ι) :
    let v := varianceRatio n p (truncated n w t)
    (w i < w j → v j < v i) ∧ (w i ≤ w j → v j ≤ v i) := by
  apply block_order standard hn hp ht hw (integrable_sq_cut _ _)
  intro a
  apply mul_left_cancel₀ (mul_pos (Nat.cast_pos.mpr (hn a.1)) hp).ne'
  rw [mul_varianceRatio _ hn hp, truncated_eq w t a, mul_assoc, mul_div_cancel₀ _ hp.ne']

open Calibration Duality

theorem geometry (hn : ∀ i, 0 < n i) (hw : ∀ i, 0 < w i) :
    Geometry (form n w) (block n) w :=
  ⟨hw, fun _ => rfl, continuous_block, block_axis hn⟩

/-- Supply the quantile, level-null, moment and order fields together at any floor. -/
theorem candidate [Nonempty ι] (hn : ∀ i, 0 < n i) (hw : ∀ i, 0 < w i)
    (hp : p ∈ Ioo (0:ℝ) 1) (c : ℝ) :
    let W := fun i => max (w i) c
    ∃ t > 0, Candidate (law n) (form n w) (block n) w n p c
      {x | form n W x ≤ t} t (varianceRatio n p (truncated n W t)) := by
  let W := fun i => max (w i) c
  have hw' : ∀ i, 0 < W i := fun i => (hw i).trans_le (le_max_left _ _)
  have he : score (form n w) (block n) (multiplier w c) = form n W :=
    funext ((geometry hn hw).score_eq c)
  obtain ⟨s, hs, hm⟩ := quantile hn hw' hp
  refine ⟨s, hs, ?_, ?_, ?_, ?_⟩
  · rw [he]
    refine ⟨hp.1, ?_, hm, fun _ => Iff.rfl⟩
    rw [form_eq]
    exact measurableSet_le (continuous_Q _).measurable measurable_const
  · rw [he]
    exact form_null hn hw' s
  · intro i
    change truncated n W s i / p = _
    rw [div_eq_iff hp.1.ne', mul_right_comm, mul_varianceRatio _ hn hp.1]
  · exact fun i j => (ratio_order hn hp.1 hs hw' i j).2

/-- Central symmetry of A is sufficient. We flip every coordinate together. -/
theorem centered {A : Set (ι → ℝ)} (ha : MeasurableSet A)
    (hs : ∀ x, x ∈ A ↔ -x ∈ A) (p : ℝ) (i : ι) :
    mean (iid standard ι) p A (fun x => x i) = 0 := by
  have hn : MeasurePreserving (fun x : ι → ℝ => -x) (iid standard ι) (iid standard ι) := by
    simpa [Pi.neg_def] using signs (fun _ : ι => (-1 : ℝ)) (fun _ => Or.inr rfl)
  let f := A.indicator (fun x => x i)
  have hm : Measurable f := (measurable_pi_apply i).indicator ha
  have he (x : ι → ℝ) : f (-x) = -f x := by
    by_cases h : x ∈ A
    · simp [f, h, (hs x).mp h]
    · simp [f, h, mt (hs x).mpr h]
  have hz : (∫ x, f x ∂iid standard ι) = 0 := by
    apply eq_zero_of_neg_eq
    calc
      _ = ∫ x, f (-x) ∂iid standard ι := by simp_rw [he, integral_neg]
      _ = _ := by rw [← integral_map hn.measurable.aemeasurable hm.aestronglyMeasurable, hn.map_eq]
  unfold mean
  rw [← integral_indicator ha, hz, zero_div]

end Rerandomization.Gaussian
