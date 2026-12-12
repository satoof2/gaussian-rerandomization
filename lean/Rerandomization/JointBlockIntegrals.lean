module

public import Rerandomization.GaussianRadial
public import Mathlib.Probability.Independence.Basic

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace Rerandomization.Gaussian.Joint
open MomentBoundary Ellipsoid

variable {ι : Type} [Fintype ι] (n : ι → ℕ) (w : ι → ℝ) (i : ι) (x y : ℝ)

def X (z : BlockCoord n → ℝ) := ∑ j, block n j z

def A := {z | X n z ≤ x ∧ form n w z ≤ y}

def F := (law n).real (A n w x y)

def G := ∫ z in A n w x y, block n i z ∂law n

theorem continuous_X : Continuous (X n) :=
  continuous_finsetSum _ fun j _ => continuous_block j

theorem continuous_Y : Continuous (form n w) := by
  rw [form_eq]
  exact continuous_Q _

theorem measurable_A : MeasurableSet (A n w x y) :=
  (measurableSet_le (continuous_X n).measurable measurable_const).inter
    (measurableSet_le (continuous_Y n w).measurable measurable_const)

theorem integrable_G : Integrable ((A n w x y).indicator (block n i)) (law n) :=
  integrable_block i |>.indicator (measurable_A n w x y)

theorem F_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < F n w x y := by
  let U := {z | X n z < x} ∩ {z | form n w z < y}
  have hu : IsOpen U := (isOpen_lt (continuous_X n) continuous_const).inter
    (isOpen_lt (continuous_Y n w) continuous_const)
  have h0 : (0 : BlockCoord n → ℝ) ∈ U := by simp [U, X, block, form, hx, hy]
  have : (law n).IsOpenPosMeasure := product_support
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  exact ((hu.measure_pos _ ⟨0, h0⟩).trans_le
    (measure_mono (show U ⊆ A n w x y from fun _ h => ⟨h.1.le, h.2.le⟩))).ne'

variable [DecidableEq ι]

def Xminus (z : BlockCoord n → ℝ) := ∑ j ∈ Finset.univ.erase i, block n j z

def Yminus (z : BlockCoord n → ℝ) := ∑ j ∈ Finset.univ.erase i, w j * block n j z

def a (z : BlockCoord n → ℝ) := x - Xminus n i z

def b (z : BlockCoord n → ℝ) := (y - Yminus n w i z) / w i

theorem continuous_Xminus : Continuous (Xminus n i) :=
  continuous_finsetSum _ fun j _ => continuous_block j

theorem continuous_Yminus : Continuous (Yminus n w i) :=
  continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_block j)

theorem continuous_a : Continuous (a n i x) :=
  continuous_const.sub (continuous_Xminus n i)

theorem continuous_b : Continuous (b n w i y) :=
  (continuous_const.sub (continuous_Yminus n w i)).div_const _

private theorem select_preserving {α β : Type} [Fintype α] [Fintype β]
    {g : β → α} (hg : Function.Injective g) :
    MeasurePreserving (fun z j => z (g j)) (iid standard α) (iid standard β) := by
  have h : iIndepFun (fun j (z : α → ℝ) => z j) (iid standard α) :=
    iIndepFun_pi (μ := fun _ => standard) (X := fun _ => id)
      (fun _ => measurable_id.aemeasurable)
  refine ⟨by fun_prop, ?_⟩
  rw [(h.precomp hg).map_fun_eq_pi_map (fun j => (measurable_pi_apply _).aemeasurable)]
  congr 1
  exact funext fun j => (measurePreserving_eval (fun _ => standard) (g j)).map_eq

/-- Draw the coordinates in block i from the second sample. -/
def refresh (t : (BlockCoord n → ℝ) × (BlockCoord n → ℝ)) (j : BlockCoord n) :=
  if j.1 = i then t.2 j else t.1 j

theorem refresh_preserving :
    MeasurePreserving (refresh n i) ((law n).prod (law n)) (law n) := by
  let g : BlockCoord n → BlockCoord n ⊕ BlockCoord n :=
    fun j => if j.1 = i then Sum.inr j else Sum.inl j
  have hg : Function.Injective g := by
    intro j k h
    unfold g at h
    split at h <;> split at h <;> simp_all
  have h := (select_preserving hg).comp (measurePreserving_sumPiEquivProdPi_symm
    (fun _ : BlockCoord n ⊕ BlockCoord n => standard))
  convert h using 1
  funext t j
  simp only [refresh, Function.comp_apply, g]
  split <;> rfl

omit [Fintype ι] in
theorem refresh_block (z t : BlockCoord n → ℝ) (j : ι) :
    block n j (refresh n i (z,t)) = if j = i then block n j t else block n j z := by
  by_cases h : j = i <;> simp [block, refresh, h]

omit [DecidableEq ι] in
theorem one_block_preserving :
    MeasurePreserving (fun (z : BlockCoord n → ℝ) (j : BlockCoord (fun _ : Unit => n i)) =>
      z ⟨i,j.2⟩) (law n) (law (fun _ : Unit => n i)) := by
  refine select_preserving (g := fun j : BlockCoord (fun _ : Unit => n i) =>
    (⟨i,j.2⟩ : BlockCoord n)) ?_
  rintro ⟨⟨⟩, j⟩ ⟨⟨⟩, k⟩ h
  simpa using h


section
omit [DecidableEq ι]
variable {n i}

theorem block_cut (hn : 0 < n i) (r : ℝ) :
    (law n).real {z | block n i z ≤ r} = C (n i) (max 0 r) ∧
    (∫ z in {z | block n i z ≤ r}, block n i z ∂law n) = J (n i) (max 0 r) := by
  rcases lt_or_ge r 0 with hr | hr
  · have he : {z | block n i z ≤ r} = ∅ :=
      eq_empty_of_forall_notMem fun z => not_le.mpr (hr.trans_le
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    simp [he, max_eq_left hr.le, C, J]
  rw [max_eq_right hr]
  let m := fun _ : Unit => n i
  have hm : ∀ j, 0 < m j := fun _ => hn
  have mp := one_block_preserving n i
  have hset : MeasurableSet {z | X m z ≤ r} :=
    measurableSet_le (continuous_X m).measurable measurable_const
  constructor
  · have h := mp.measure_preimage hset.nullMeasurableSet
    have h' : (law n).real {z | block n i z ≤ r} = (law m).real {z | X m z ≤ r} := by
      simpa only [measureReal_def, preimage_ofPred_eq, X, m, block, Fintype.sum_unique] using congrArg ENNReal.toReal h
    rw [h']
    simpa only [Fintype.sum_unique, m, X] using radial_mass hm r hr
  · have h' : (∫ z in {z | X m z ≤ r}, X m z ∂law m) = J (n i) r := by
      simpa only [Fintype.sum_unique, m, X] using radial_moment hm r hr
    rw [← h', ← mp.map_eq, setIntegral_map hset (continuous_X m).measurable.aestronglyMeasurable
      mp.measurable.aemeasurable]
    simp only [preimage_ofPred_eq, X, m, block, Fintype.sum_unique]

end


variable {n w i}

omit [DecidableEq ι] in
theorem block_map (hn : 0 < n i) :
    (law n).map (block n i) = gammaMeasure (n i / 2) (1 / 2) := by
  let m := fun _ : Unit => n i
  have h := radial_map (n := m) (fun _ => hn)
  have mp := one_block_preserving n i
  rw [← mp.map_eq, Measure.map_map (continuous_finsetSum _ (fun j _ => continuous_block (n := m) j)).measurable mp.measurable] at h
  simpa only [m, block, Function.comp_def, Fintype.sum_unique] using! h

theorem refresh_mem (hw : 0 < w i) (z t : BlockCoord n → ℝ) :
    refresh n i (z,t) ∈ A n w x y ↔
      block n i t ≤ min (a n i x z) (b n w i y z) := by
  have he (v : ι → ℝ) :
      form n v (refresh n i (z,t)) = Yminus n v i z + v i * block n i t := by
    unfold form Yminus
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), refresh_block, ite_eq_left rfl]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [refresh_block, ite_eq_right (Finset.mem_erase.mp hj).1]
  have hx := he (fun _ => 1)
  simp only [form, Yminus, one_mul] at hx
  change (X n _ ≤ x ∧ form n w _ ≤ y) ↔ _
  unfold X a Xminus b
  rw [hx, he, le_min_iff, le_div_iff₀ hw, mul_comm (block n i t)]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

theorem refresh_integral (i : ι) {f : (BlockCoord n → ℝ) → ℝ} (hf : Integrable f (law n)) :
    (∫ z, f z ∂law n) = ∫ z, ∫ t, f (refresh n i (z,t)) ∂law n ∂law n := by
  have h := refresh_preserving n i
  have h' := (h.integrable_comp hf.aestronglyMeasurable).mpr hf
  refine Eq.trans ?_ (integral_prod _ h')
  have hm : AEStronglyMeasurable f (((law n).prod (law n)).map (refresh n i)) := by
    rw [h.map_eq]
    exact hf.aestronglyMeasurable
  exact (congrArg (fun μ => ∫ z, f z ∂μ) h.map_eq.symm).trans
    (integral_map h.measurable.aemeasurable hm)

variable {x y}

theorem F_eq (hn : 0 < n i) (hw : 0 < w i) (x y : ℝ) :
    F n w x y = ∫ z, C (n i) (cap (a n i x z) (b n w i y z)) ∂law n := by
  let f := (A n w x y).indicator (fun _ => (1 : ℝ))
  have hf : Integrable f (law n) :=
    (integrable_const _).indicator (measurable_A n w x y)
  have he : F n w x y = ∫ z, f z ∂law n := by
    simp [F, f, integral_indicator (measurable_A n w x y)]
  rw [he, refresh_integral i hf]
  apply integral_congr_ae
  filter_upwards with z
  let r := min (a n i x z) (b n w i y z)
  have hs : MeasurableSet {t | block n i t ≤ r} :=
    measurableSet_le (continuous_block i).measurable measurable_const
  rw [cap, ← (block_cut hn r).1, ← integral_indicator_one hs]
  apply integral_congr_ae
  filter_upwards with t
  simp only [f, indicator, refresh_mem x y hw, mem_ofPred_eq, r, Pi.one_apply]

theorem G_eq (hn : 0 < n i) (hw : 0 < w i) (x y : ℝ) :
    G n w i x y = ∫ z, J (n i) (cap (a n i x z) (b n w i y z)) ∂law n := by
  unfold G
  rw [← integral_indicator (measurable_A n w x y), refresh_integral i (integrable_G n w i x y)]
  apply integral_congr_ae
  filter_upwards with z
  let r := min (a n i x z) (b n w i y z)
  have hs : MeasurableSet {t | block n i t ≤ r} :=
    measurableSet_le (continuous_block i).measurable measurable_const
  rw [cap, ← (block_cut hn r).2, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards with t
  simp only [indicator, refresh_mem x y hw, mem_ofPred_eq, r, refresh_block, ite_true]

end Rerandomization.Gaussian.Joint
