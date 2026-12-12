module

public import Rerandomization.ContourQuantile
public import Rerandomization.EllipsoidProportionality

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Rerandomization.Gaussian.Joint

variable {ι : Type} [Fintype ι] [Nonempty ι] {n : ι → ℕ} {w u : ι → ℝ}
    {x y p c d : ℝ} (hn : ∀ i, 0 < n i) (hw : ∀ i, 0 < w i) (hp : p ∈ Ioo (0:ℝ) 1)

local notation "D" => model hn hw hp

theorem floor_ae_iff (hd : d ∈ Icc (D).a (D).b) (hc : c ∈ Icc (D).a (D).b) :
    (D).B d =ᵐ[law n] (D).B c ↔ c = d := by
  have : (law n).IsOpenPosMeasure := product_support
  refine ⟨fun e => ?_, fun e => by rw [e]⟩
  exact ((D).geom.identify ((D).cand d).quantile ((D).cand c).quantile
    ((D).ht d) ((D).ht c) e (lo := (D).lo) (hi := (D).hi) hd hc).2.symm

theorem left_floor_iff (hx : 0 < x) (hy : 0 < y) (hF : F n w x y = p)
    (hc : c ∈ Icc (D).a (D).b) (hl : ratio x y ≤ (D).a) :
    A n w x y =ᵐ[law n] (D).B c ↔ c = (D).a := by
  obtain ⟨h₁,h₂⟩ := thresholds_of_mass hn hw hp hx hy hF
  have e := A_left hn hw hp (z := ratio x y) (div_pos hy hx) hl
  rw [h₁,h₂] at e
  rw [e, floor_ae_iff hn hw hp (left_mem_Icc.mpr ((D).lower (D).hi)) hc]

theorem right_floor_iff (hx : 0 < x) (hy : 0 < y) (hF : F n w x y = p)
    (hc : c ∈ Icc (D).a (D).b) (hr : (D).b ≤ ratio x y) :
    A n w x y =ᵐ[law n] (D).B c ↔ c = (D).b := by
  obtain ⟨h₁,h₂⟩ := thresholds_of_mass hn hw hp hx hy hF
  have e := A_right hn hw hp (z := ratio x y) (div_pos hy hx) hr
  rw [h₁,h₂] at e
  rw [e, floor_ae_iff hn hw hp (right_mem_Icc.mpr ((D).lower (D).hi)) hc]

include hw in
theorem one_threshold_event [Subsingleton ι] (hu : ∀ i, 0 < u i)
    (hx : 0 < x) (hy : 0 < y) (hF : F n w x y = p) :
    A n w x y = formEvent hn hu hp := by
  obtain ⟨z,hz,e⟩ := representative hn hw hp hx hy hF
  rw [singleton_interval hn hw hp, mem_singleton_iff] at hz
  subst z
  rw [e, A_left hn hw hp (z := (D).a) ((D).geom.pos (D).lo) le_rfl,
    ← formEvent_lower hn hw hp, formEvent_one hn hw hu hp]

omit [Nonempty ι] in
private theorem unit_le {f g : (BlockCoord n → ℝ) → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hg0 : ∀ v, 0 ≤ g v)
    (sf : ∀ (r : ℝ), 0 < r → ∀ v, f (√r • v) = r * f v)
    (sg : ∀ (r : ℝ), 0 < r → ∀ v, g (√r • v) = r * g v)
    (he : {v | f v ≤ 1} =ᵐ[law n] {v | g v ≤ 1}) (v) : f v ≤ g v := by
  by_contra! h
  obtain ⟨s, hs, ht⟩ := exists_between h
  have hp := (hg0 v).trans_lt hs
  have : (law n).IsOpenPosMeasure := product_support
  let U := {u | 1 < f u} ∩ {u | g u < 1}
  have ho : IsOpen U := (isOpen_lt continuous_const hf).inter (isOpen_lt hg continuous_const)
  have hv : U.Nonempty := by
    refine ⟨√(s⁻¹) • v, ?_, ?_⟩
    · change 1 < f _
      rw [sf _ (inv_pos.mpr hp), lt_inv_mul_iff₀ hp, mul_one]
      exact ht
    · change g _ < 1
      rw [sg _ (inv_pos.mpr hp), inv_mul_lt_iff₀ hp, mul_one]
      exact hs
  have sub : U ⊆ symmDiff {u | f u ≤ 1} {u | g u ≤ 1} :=
    fun z hu => mem_symmDiff.mpr (.inr ⟨le_of_lt (show g z < 1 from hu.2),
      not_le.mpr (show 1 < f z from hu.1)⟩)
  exact ((ho.measure_pos _ hv).trans_le (measure_mono sub)).ne
    (measure_symmDiff_eq_zero_iff.mpr he).symm

omit [Nonempty ι] in
private theorem scale_form (w : ι → ℝ) (r : ℝ) (hr : 0 < r) (v : BlockCoord n → ℝ) :
    form n w (√r • v) = r * form n w v := by
  rw [form_eq]
  simp only [Ellipsoid.Q, Pi.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt hr.le,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [Nonempty ι] in
theorem score_eq_of_ae (hu : ∀ i, 0 < u i) (hx : 0 < x) (hy : 0 < y)
    (he : A n w x y =ᵐ[law n] {v | form n u v ≤ 1}) (v : BlockCoord n → ℝ) :
    max (X n v / x) (form n w v / y) = form n u v := by
  let f := fun z => max (X n z / x) (form n w z / y)
  have hf : Continuous f := ((continuous_X n).div_const x).max ((continuous_Y n w).div_const y)
  have hx1 : X n = form n (fun _ => 1) := by ext; simp [X, form]
  have sf (r : ℝ) (hr : 0 < r) (z) : f (√r • z) = r * f z := by
    simp only [f, hx1, scale_form _ r hr, mul_div_assoc, mul_max_of_nonneg _ _ hr.le]
  have eq : {z | f z ≤ 1} = A n w x y := by
    ext z
    simp [f, A, max_le_iff, div_le_iff₀ hx, div_le_iff₀ hy]
  rw [← eq] at he
  have hf0 (z) : 0 ≤ f z := le_max_of_le_left (div_nonneg
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hx.le)
  have hu0 (z) : 0 ≤ form n u z := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hu i).le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact le_antisymm (unit_le hf (continuous_Y n u) hu0 sf (scale_form u) he v)
    (unit_le (continuous_Y n u) hf hf0 (scale_form u) sf he.symm v)

omit [Fintype ι] [Nonempty ι] in
include hn in
private theorem block_radii (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) :
    ∃ v : BlockCoord n → ℝ, ∀ i, block n i v = r i := by
  refine ⟨fun j => if j.2.val = 0 then √(r j.1) else 0, fun i => ?_⟩
  unfold block
  rw [Finset.sum_eq_single (⟨0, hn i⟩ : Fin (n i))]
  · simp [Real.sq_sqrt (hr i)]
  · intro j _ hj
    have hj0 : j.val ≠ 0 := fun e => hj (Fin.ext e)
    simp [hj0]
  · simp

omit [Nonempty ι] in
include hn in
theorem interior_ne_unit (hu : ∀ i, 0 < u i) (hx : 0 < x) (hy : 0 < y)
    {i j : ι} (hi : w i < ratio x y) (hj : ratio x y < w j) :
    ¬ A n w x y =ᵐ[law n] {v | form n u v ≤ 1} := by
  classical
  intro he
  have eq := score_eq_of_ae hu hx hy he
  have axis (k : ι) : max (1 / x) (w k / y) = u k := by
    obtain ⟨v,hv⟩ := Calibration.block_axis hn k 1 one_pos
    simpa [X, form, block, hv, mul_ite] using eq v
  have hl : w i / y < 1 / x := by
    rw [div_lt_div_iff₀ hy hx, one_mul]
    exact (lt_div_iff₀ hx).mp hi
  have hh : 1 / x < w j / y := by
    rw [div_lt_div_iff₀ hx hy, one_mul]
    exact (div_lt_iff₀ hx).mp hj
  obtain ⟨v,hv⟩ := block_radii hn (fun k => (if k = i then 1 else 0) +
    (if k = j then 1 else 0)) (by intro k; split_ifs <;> norm_num)
  have e := eq v
  simp only [X, form, hv, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, add_div] at e
  rw [← axis i, ← axis j, max_eq_left hl.le, max_eq_right hh.le] at e
  exact (max_lt (add_lt_add_right hh _) (add_lt_add_left hl _)).ne e

omit [Nonempty ι] in
include hn in
theorem interior_ne_ellipsoid (hu : ∀ i, 0 < u i) (hx : 0 < x) (hy : 0 < y)
    {i j : ι} (hi : w i < ratio x y) (hj : ratio x y < w j) {t : ℝ} (ht : 0 < t) :
    ¬ A n w x y =ᵐ[law n] {v | form n u v ≤ t} := by
  have e : {v | form n u v ≤ t} = {v | form n (fun k => u k / t) v ≤ 1} := by
    ext v
    have scale : form n (fun k => u k / t) v = form n u v / t := by
      simp only [form, div_mul_eq_mul_div, Finset.sum_div]
    simp only [mem_ofPred_eq, scale, div_le_iff₀ ht, one_mul]
  rw [e]
  exact interior_ne_unit hn (fun k => div_pos (hu k) ht) hx hy hi hj

/-- Proposition 2, including the two boundary rays. -/
theorem two_threshold_iff (hx : 0 < x) (hy : 0 < y) (hF : F n w x y = p)
    (hc : c ∈ Icc (D).a (D).b) :
    A n w x y =ᵐ[law n] (D).B c ↔
      (ratio x y ≤ (D).a ∧ c = (D).a) ∨ ((D).b ≤ ratio x y ∧ c = (D).b) := by
  constructor
  · intro he
    rcases le_or_gt (ratio x y) (D).a with hl | hl
    · exact .inl ⟨hl, (left_floor_iff hn hw hp hx hy hF hc hl).mp he⟩
    rcases le_or_gt (D).b (ratio x y) with hr | hr
    · exact .inr ⟨hr, (right_floor_iff hn hw hp hx hy hF hc hr).mp he⟩
    rw [← formEvent_floor hn hw hp c] at he
    have hu := fun i => (hw i).trans_le (le_max_left (w i) c)
    exact (interior_ne_ellipsoid hn hu hx hy (i := (D).lo) (j := (D).hi)
      hl hr (formThreshold_pos hn hu hp) he).elim
  · rintro (⟨hl, e⟩ | ⟨hr, e⟩)
    · exact (left_floor_iff hn hw hp hx hy hF hc hl).mpr e
    · exact (right_floor_iff hn hw hp hx hy hF hc hr).mpr e

theorem two_threshold_ne_interior (hx : 0 < x) (hy : 0 < y) (hF : F n w x y = p)
    (hc : c ∈ Ioo (D).a (D).b) : ¬ A n w x y =ᵐ[law n] (D).B c := by
  rw [two_threshold_iff hn hw hp hx hy hF (Ioo_subset_Icc_self hc)]
  exact fun h => h.elim (fun e => hc.1.ne' e.2) (fun e => hc.2.ne e.2)

end Rerandomization.Gaussian.Joint
