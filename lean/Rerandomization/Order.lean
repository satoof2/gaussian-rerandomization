module

public import Rerandomization.Moments

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Classical
namespace Rerandomization.Ellipsoid

variable {ι : Type} [Fintype ι]

/-- All blocks raised to the floor attain the largest variance. -/
theorem floor_max [Nonempty ι] {lam v : ι → ℝ} {c : ℝ}
    (order : ∀ i j, max (lam i) c ≤ max (lam j) c → v j ≤ v i)
    (i : ι) (hi : lam i ≤ c) : maxVarianceRatio v = v i := by
  obtain ⟨j,hj,_⟩ := weightedRatio_attained v (show (0:ℝ) < 1 by norm_num)
  apply le_antisymm
  · rw [← hj]
    exact order i j (by rw [max_eq_right hi]; exact le_max_right _ _)
  · simpa [ite_mul] using weightedRatio_le_max v (fun k => if k = i then 1 else 0)
      (by intro k; split <;> norm_num) (by simp)

def Q (w x : ι → ℝ) : ℝ := ∑ i, w i * x i ^ 2

def swap (a b : ι) (x : ι → ℝ) : ι → ℝ := fun i => x (Equiv.swap a b i)

theorem swap_diff (a b : ι) (w x : ι → ℝ) :
    Q w (swap a b x) - Q w x = (w b - w a) * (x a ^ 2 - x b ^ 2) := by
  by_cases hab : a = b
  · subst b; simp [Q, swap]
  unfold Q
  rw [← Finset.sum_sub_distrib]
  have h : ∀ i, w i * swap a b x i ^ 2 - w i * x i ^ 2 =
      (if i = a then w a * (x b ^ 2 - x a ^ 2) else 0) +
      (if i = b then w b * (x a ^ 2 - x b ^ 2) else 0) := by
    intro i
    by_cases ha : i = a
    · subst i; simp [swap, hab]; ring
    by_cases hb : i = b
    · subst i; simp [swap, ha]; ring
    simp [swap, ha, hb, Equiv.swap_apply_of_ne_of_ne ha hb]
  simp_rw [h]
  rw [Finset.sum_add_distrib]
  simp
  ring

theorem sign_eq (w x s : ι → ℝ) (hs : ∀ i, s i ^ 2 = 1) :
    Q w (fun i => s i * x i) = Q w x := by
  simp [Q, mul_pow, hs]


variable (ν : Measure ℝ) [SigmaFinite ν]

abbrev iid (ι : Type) [Fintype ι] := Measure.pi (fun _ : ι => ν)

omit [Fintype ι] in
theorem swap_pi (a b : ι) :
    swap a b = ⇑(MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) (Equiv.swap a b)) := by
  funext x i
  obtain ⟨j, rfl⟩ := (Equiv.swap a b).surjective i
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  simp [swap]

theorem swap_integral (a b : ι) (f : (ι → ℝ) → ℝ) :
    (∫ x, f (swap a b x) ∂iid ν ι) = ∫ x, f x ∂iid ν ι := by
  rw [swap_pi]
  exact (measurePreserving_piCongrLeft (fun _ : ι => ν) (Equiv.swap a b)).integral_comp' f

def sq (w : ι → ℝ) (t : ℝ) (i : ι) (x : ι → ℝ) : ℝ :=
  if Q w x ≤ t then x i ^ 2 else 0

def moment (w : ι → ℝ) (t : ℝ) (i : ι) : ℝ :=
  ∫ x, sq w t i x ∂iid ν ι

theorem equal_weight {a b : ι} {w : ι → ℝ} (t : ℝ) (h : w a = w b) :
    moment ν w t a = moment ν w t b := by
  unfold moment
  rw [← swap_integral ν a b (sq w t a)]
  apply integral_congr_ae
  filter_upwards with x
  have e := swap_diff a b w x
  rw [h, sub_self, zero_mul] at e
  simp [sq, sub_eq_zero.mp e, show swap a b x a = x b by simp [swap]]

omit [Fintype ι] in
/-- Identify the diagonal without permuting whole blocks. -/
theorem block_diag {n : ι → ℕ} {mean : BlockCoord n → ℝ}
    {A : BlockCoord n → BlockCoord n → ℝ} {G : ι → ℝ} {F : ℝ}
    (h : MomentSymmetry mean A) (hn : ∀ i, 0 < n i) (hp : 0 < F)
    (tr : ∀ i, ∑ j : Fin (n i), A ⟨i,j⟩ ⟨i,j⟩ = G i / F)
    (a : BlockCoord n) : A a a - mean a * mean a = varianceRatio n F G a.1 := by
  simpa using h.covariance_eq hn hp tr a a

variable {a b : ι} {w : ι → ℝ} {t : ℝ}

def pair (w : ι → ℝ) (t : ℝ) (a b : ι) (x : ι → ℝ) :=
  (sq w t a x - sq w t b x) +
    (sq w t a (swap a b x) - sq w t b (swap a b x))

theorem pair_sign (hw : w a < w b) (x : ι → ℝ) :
    0 ≤ pair w t a b x ∧
    (Q w x < t → t < Q w (swap a b x) → 0 < pair w t a b x) := by
  have e := swap_diff a b w x
  have hp := sub_pos.mpr hw
  have ha : swap a b x a = x b := by simp [swap]
  have hb : swap a b x b = x a := by simp [swap]
  by_cases h : Q w x ≤ t <;> by_cases k : Q w (swap a b x) ≤ t
  · simp [pair, sq, h, k, ha, hb]
  · have d : 0 < x a ^ 2 - x b ^ 2 :=
      pos_of_mul_pos_right (e ▸ sub_pos.mpr (lt_of_le_of_lt h (not_le.mp k))) hp.le
    simp [pair, sq, h, k, d, d.le]
  · have d : x a ^ 2 - x b ^ 2 < 0 :=
      neg_of_mul_neg_right (e ▸ sub_neg.mpr (lt_of_le_of_lt k (not_le.mp h))) hp.le
    simp [pair, sq, h, k, ha, hb, (sub_neg.mp d).le, not_lt.mpr (not_le.mp h).le]
  · simp [pair, sq, h, k, not_lt.mpr (not_le.mp h).le]

theorem strict_region (ha : 0 < w a) (hw : w a < w b) (ht : 0 < t) :
    let U := {x | Q w x < t} ∩ {x | t < Q w (swap a b x)}
    IsOpen U ∧ U.Nonempty := by
  have hq : Continuous (Q w) := by unfold Q; fun_prop
  have hs : Continuous (swap a b) := by unfold swap; fun_prop
  refine ⟨(isOpen_lt hq continuous_const).inter (isOpen_lt continuous_const (hq.comp hs)), ?_⟩
  have hb := ha.trans hw
  obtain ⟨r, hr, hr'⟩ := exists_between (div_lt_div_of_pos_left ht ha hw)
  have hne : b ≠ a := fun e => hw.ne (congrArg w e.symm)
  let x : ι → ℝ := fun i => if i = a then Real.sqrt r else 0
  have hsqr := Real.sq_sqrt (le_of_lt ((div_pos ht hb).trans hr))
  have hx : Q w x = w a * r := by
    simp [Q, x, ite_pow, mul_ite, hsqr]
  have he := swap_diff a b w x
  rw [hx, show x a ^ 2 = r by simpa [x] using hsqr, show x b = 0 by simp [x, hne]] at he
  refine ⟨x, ?_, ?_⟩
  · change Q w x < t
    rw [hx, mul_comm]
    exact (lt_div_iff₀ ha).mp hr'
  · change t < Q w (swap a b x)
    linarith [(div_lt_iff₀ hb).mp hr]

theorem moment_strict [(iid ν ι).IsOpenPosMeasure]
    (ha : 0 < w a) (hw : w a < w b) (ht : 0 < t)
    (hi : ∀ i, Integrable (sq w t i) (iid ν ι)) :
    moment ν w t b < moment ν w t a := by
  let f := fun x => sq w t a x - sq w t b x
  have hf : Integrable f (iid ν ι) := (hi a).sub (hi b)
  have hg : Integrable (f ∘ swap a b) (iid ν ι) := by
    rw [swap_pi]
    exact ((measurePreserving_piCongrLeft (fun _ : ι => ν) (Equiv.swap a b)).integrable_comp
      hf.aestronglyMeasurable).mpr hf
  have hp : 0 < ∫ x, pair w t a b x ∂iid ν ι := by
    apply (integral_pos_iff_support_of_nonneg (fun x => (pair_sign hw x).1) (hf.add hg)).mpr
    obtain ⟨ho, hn⟩ := strict_region ha hw ht
    apply lt_of_lt_of_le (ho.measure_pos (iid ν ι) hn)
    exact measure_mono fun x hx => ((pair_sign hw x).2 hx.1 hx.2).ne'
  change 0 < ∫ x, f x + (f ∘ swap a b) x ∂iid ν ι at hp
  rw [integral_add hf hg] at hp
  simp only [Function.comp_apply, swap_integral] at hp
  unfold f at hp
  rw [integral_sub (hi a) (hi b)] at hp
  unfold moment
  linarith

/-- Comparison at block level, using one coordinate from each block. -/
theorem block_order {n : ι → ℕ} {G w : ι → ℝ} {F t : ℝ}
    [(iid ν (BlockCoord n)).IsOpenPosMeasure]
    (hn : ∀ i, 0 < n i) (hp : 0 < F) (ht : 0 < t) (hw : ∀ i, 0 < w i)
    (hi : ∀ a : BlockCoord n, Integrable (sq (fun k : BlockCoord n => w k.1) t a)
      (iid ν (BlockCoord n)))
    (hd : ∀ a : BlockCoord n, moment ν (fun k : BlockCoord n => w k.1) t a / F =
      varianceRatio n F G a.1)
    (i j : ι) :
    (w i < w j → varianceRatio n F G j < varianceRatio n F G i) ∧
    (w i ≤ w j → varianceRatio n F G j ≤ varianceRatio n F G i) := by
  let a : BlockCoord n := ⟨i, 0, hn i⟩
  let b : BlockCoord n := ⟨j, 0, hn j⟩
  let W := fun k : BlockCoord n => w k.1
  have hs : w i < w j → varianceRatio n F G j < varianceRatio n F G i := by
    intro h
    exact (hd b) ▸ (hd a) ▸ div_lt_div_of_pos_right
      (moment_strict ν (w := W) (a := a) (b := b) (hw i) h ht hi) hp
  refine ⟨hs, fun h => ?_⟩
  rcases h.eq_or_lt with e | l
  · have he := equal_weight ν (w := W) (a := a) (b := b) t e
    exact ((hd b).symm.trans ((congrArg (· / F) he.symm).trans (hd a))).le
  · exact (hs l).le


theorem sign_preserving (s : ι → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hneg : MeasurePreserving (fun x : ℝ => -x) ν ν) :
    MeasurePreserving (fun x i => s i * x i) (iid ν ι) (iid ν ι) := by
  apply measurePreserving_pi (fun _ : ι => ν) (fun _ : ι => ν) (f := fun i x => s i * x)
  intro i
  rcases hs i with h | h
  · simp only [h, one_mul]
    exact MeasurePreserving.id ν
  · simpa [h] using hneg

/-- The common maximum at every block below or at the floor. -/
theorem floor_variance [Nonempty ι] {n : ι → ℕ} {G lam : ι → ℝ} {F t c : ℝ}
    [(iid ν (BlockCoord n)).IsOpenPosMeasure]
    {mean : BlockCoord n → ℝ} {A : BlockCoord n → BlockCoord n → ℝ}
    (h : MomentSymmetry mean A) (hn : ∀ i, 0 < n i) (hp : 0 < F)
    (ht : 0 < t) (hl : ∀ i, 0 < lam i)
    (tr : ∀ i, ∑ j : Fin (n i), A ⟨i,j⟩ ⟨i,j⟩ = G i / F)
    (hi : ∀ a : BlockCoord n,
      Integrable (sq (fun k : BlockCoord n => max (lam k.1) c) t a) (iid ν (BlockCoord n)))
    (raw : ∀ a : BlockCoord n,
      moment ν (fun k : BlockCoord n => max (lam k.1) c) t a / F = A a a)
    (i : ι) (hi' : lam i ≤ c) :
    maxVarianceRatio (varianceRatio n F G) = varianceRatio n F G i := by
  apply floor_max _ i hi'
  intro j k
  apply (block_order ν hn hp ht (w := fun l => max (lam l) c)
    (fun l => lt_max_of_lt_left (hl l)) hi (G := G) _ j k).2
  intro a
  rw [raw]
  simpa [h.mean_zero] using block_diag h hn hp tr a

end Rerandomization.Ellipsoid
