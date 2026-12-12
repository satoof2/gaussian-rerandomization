module

public import Rerandomization.MomentAlgebra
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

@[expose] public section
open Set Filter Topology
noncomputable section

namespace Rerandomization.Contour

variable {x y : ℝ → ℝ} {z p fx fy dx dy : ℝ} {F U : ℝ × ℝ → ℝ}

/-- Total differentiability, with the two entries of the differential specified. -/
def PartialData (F : ℝ × ℝ → ℝ) (w : ℝ × ℝ) (a b : ℝ) : Prop :=
  ∃ D : (ℝ × ℝ) →L[ℝ] ℝ, HasFDerivAt F D w ∧ ∀ u v, D (u,v) = a * u + b * v

theorem chain (h : PartialData U (x z, y z) fx fy)
    (hx : HasDerivAt x dx z) (hy : HasDerivAt y dy z) :
    HasDerivAt (fun r => U (x r, y r)) (fx * dx + fy * dy) z := by
  obtain ⟨D, hd, he⟩ := h
  rw [← he]
  exact hd.comp_hasDerivAt z (hx.prodMk hy)

/-- Differentiate a locally constant level along an already differentiable branch. -/
theorem thresholds (hx : DifferentiableAt ℝ x z)
    (hf : PartialData F (x z, z * x z) fx fy)
    (hp : ∀ᶠ r in 𝓝 z, F (x r, r * x r) = p) (hh : 0 < fx + z * fy) :
    HasDerivAt x (-(x z * fy) / (fx + z * fy)) z ∧
    HasDerivAt (fun r => r * x r) (x z * fx / (fx + z * fy)) z := by
  have hy := (hasDerivAt_id' z).mul hx.hasDerivAt
  have hc := chain (y := fun r => r * x r) hf hx.hasDerivAt hy
  have he := hc.unique ((hasDerivAt_const z p).congr_of_eventuallyEq hp)
  change fx * deriv x z + fy * (1 * x z + z * deriv x z) = 0 at he
  constructor
  · rw [← show deriv x z = -(x z * fy) / (fx + z * fy) from
      (eq_div_iff hh.ne').mpr (by linarith)]
    exact hx.hasDerivAt
  · rw [← show 1 * x z + z * deriv x z = x z * fx / (fx + z * fy) from
      (eq_div_iff hh.ne').mpr (by linear_combination z * he)]
    exact hy

/-- On an open spectral gap, a and b are the corresponding rows of PU and QU. -/
theorem state_deriv {a b : ℝ}
    (hu : PartialData U (x z, z * x z) a b)
    (hx : HasDerivAt x (-(x z * fy) / (fx + z * fy)) z)
    (hy : HasDerivAt (fun r => r * x r) (x z * fx / (fx + z * fy)) z) :
    HasDerivAt (fun r => U (x r, r * x r))
      (x z / (fx + z * fy) * (fx * b - fy * a)) z := by
  convert chain (y := fun r => r * x r) hu hx hy using 1
  ring

variable {ι : Type} [Fintype ι] {lam T S : ι → ℝ} {G : ι → ℝ × ℝ → ℝ}

def loss (lam : ι → ℝ) (G : ι → ℝ × ℝ → ℝ) (p : ℝ) (x : ℝ → ℝ) (z : ℝ) :=
  (∑ i, lam i * G i (x z, z * x z)) / p

theorem loss_eq {n : ι → ℕ} (hn : ∀ i, 0 < n i) (hp : 0 < p) :
    loss lam G p x z =
      momentLoss n lam (varianceRatio n p (fun i => G i (x z, z * x z))) :=
  (momentLoss_eq_sum_div lam _ hn hp).symm

theorem loss_deriv
    (hg : ∀ i, PartialData (G i) (x z, z * x z) (T i) (S i))
    (hx : HasDerivAt x (-(x z * fy) / (fx + z * fy)) z)
    (hy : HasDerivAt (fun r => r * x r) (x z * fx / (fx + z * fy)) z)
    (hs : ∑ i, lam i * S i = z * x z * fy) :
    HasDerivAt (loss lam G p x)
      ((z * x z * fx - ∑ i, lam i * T i) / p * (x z * fy / (fx + z * fy))) z := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (state_deriv (hg i) hx hy).const_mul (lam i))
  convert hd.div_const p using 1
  · rfl
  calc
    _ = (x z / (fx + z * fy) *
        (fx * (∑ i, lam i * S i) - fy * (∑ i, lam i * T i))) / p := by rw [hs]; ring
    _ = _ := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring

theorem interior_signs {L : ℝ → ℝ} {d : ℝ}
    (hx : HasDerivAt x (-(x z * fy) / (fx + z * fy)) z)
    (hl : HasDerivAt L (d / p * (x z * fy / (fx + z * fy))) z)
    (hpos : 0 < x z) (hf : 0 < fy) (hh : 0 < fx + z * fy)
    (hp : 0 < p) (hd : 0 < d) :
    deriv x z < 0 ∧ 0 < deriv L z := by
  rw [hx.deriv, hl.deriv]
  exact ⟨div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos hpos hf)) hh,
    mul_pos (div_pos hd hp) (div_pos (mul_pos hpos hf) hh)⟩

/-- Reparametrize by x on a continuous local inverse branch r. -/
theorem loss_deriv_x {L r : ℝ → ℝ} {d : ℝ}
    (hx : HasDerivAt x (-(x z * fy) / (fx + z * fy)) z)
    (hl : HasDerivAt L (d / p * (x z * fy / (fx + z * fy))) z)
    (hpos : 0 < x z) (hf : 0 < fy) (hh : 0 < fx + z * fy)
    (hp : 0 < p) (hd : 0 < d)
    (hr : ContinuousAt r (x z)) (he : r (x z) = z)
    (hi : ∀ᶠ w in 𝓝 (x z), x (r w) = w) :
    HasDerivAt (L ∘ r) (-(d / p)) (x z) ∧ deriv (L ∘ r) (x z) < 0 := by
  have hn := (div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos hpos hf)) hh).ne
  have hr' := HasDerivAt.of_local_left_inverse hr (by rw [he]; exact hx) hn hi
  have hl' := HasDerivAt.comp (x z) (h := r) (h₂ := L)
    (h₂' := d / p * (x z * fy / (fx + z * fy))) (by rw [he]; exact hl) hr'
  rw [neg_div, inv_neg, mul_neg, mul_assoc,
    mul_inv_cancel₀ (div_pos (mul_pos hpos hf) hh).ne', mul_one] at hl'
  exact ⟨hl', hl'.deriv.symm ▸ neg_lt_zero.mpr (div_pos hd hp)⟩

variable {a c τ : ℝ} {L V : ℝ → ℝ}

/-- Split at the finitely many knots. Only continuity is used there. -/
theorem directions (knots : Finset ℝ) (hx : ContinuousOn x (Icc a c))
    (hl : ContinuousOn L (Icc a c))
    (hd : ∀ z ∈ Ioo a c, z ∉ knots → deriv x z < 0 ∧ 0 < deriv L z) :
    StrictAntiOn x (Icc a c) ∧ StrictMonoOn L (Icc a c) := by
  induction knots using Finset.induction_on generalizing a c with
  | empty =>
    constructor
    · apply strictAntiOn_of_deriv_neg (convex_Icc a c) hx
      rw [interior_Icc]
      exact fun z hz => (hd z hz (by simp)).1
    · apply strictMonoOn_of_deriv_pos (convex_Icc a c) hl
      rw [interior_Icc]
      exact fun z hz => (hd z hz (by simp)).2
  | @insert b s _ ih =>
    by_cases hb : b ∈ Ioo a c
    · have h₁ := ih (hx.mono (Icc_subset_Icc_right hb.2.le))
        (hl.mono (Icc_subset_Icc_right hb.2.le)) (fun z hz h =>
          hd z ⟨hz.1, hz.2.trans hb.2⟩ (by simp [hz.2.ne, h]))
      have h₂ := ih (hx.mono (Icc_subset_Icc_left hb.1.le))
        (hl.mono (Icc_subset_Icc_left hb.1.le)) (fun z hz h =>
          hd z ⟨hb.1.trans hz.1, hz.2⟩ (by simp [hz.1.ne', h]))
      have pair (u : ℝ) (hu : u ∈ Icc a c) (v : ℝ) (hv : v ∈ Icc a c) (huv : u < v) :
          x v < x u ∧ L u < L v := by
        rcases le_or_gt v b with hvb | hbv
        · exact ⟨h₁.1 ⟨hu.1, huv.le.trans hvb⟩ ⟨hv.1, hvb⟩ huv,
            h₁.2 ⟨hu.1, huv.le.trans hvb⟩ ⟨hv.1, hvb⟩ huv⟩
        rcases le_or_gt b u with hbu | hub
        · exact ⟨h₂.1 ⟨hbu, hu.2⟩ ⟨hbv.le, hv.2⟩ huv, h₂.2 ⟨hbu, hu.2⟩ ⟨hbv.le, hv.2⟩ huv⟩
        have left : u ∈ Icc a b := ⟨hu.1, hub.le⟩
        have right : v ∈ Icc b c := ⟨hbv.le, hv.2⟩
        exact ⟨(h₂.1 (left_mem_Icc.mpr hb.2.le) right hbv).trans
            (h₁.1 left (right_mem_Icc.mpr hb.1.le) hub),
          (h₁.2 left (right_mem_Icc.mpr hb.1.le) hub).trans
            (h₂.2 (left_mem_Icc.mpr hb.2.le) right hbv)⟩
      exact ⟨fun u hu v hv huv => (pair u hu v hv huv).1,
        fun u hu v hv huv => (pair u hu v hv huv).2⟩
    · exact ih hx hl fun z hz h => hd z hz (by
        have hne : z ≠ b := fun e => hb (e ▸ hz)
        simp [hne, h])

def feasible (a c τ : ℝ) (V : ℝ → ℝ) := {z ∈ Icc a c | V z ≤ τ}

end Rerandomization.Contour
