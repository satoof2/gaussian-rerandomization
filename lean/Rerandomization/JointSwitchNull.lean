module

public import Rerandomization.Gaussian

@[expose] public section
noncomputable section
open MeasureTheory

namespace Rerandomization.Gaussian.Joint

variable {ι : Type} [Fintype ι] {n : ι → ℕ} {w : ι → ℝ} {i j : ι}

/-- A single nonzero coefficient on a nonempty block suffices, of either sign. -/
theorem signed_level_null (hn : 0 < n j) (hw : w j ≠ 0) (t : ℝ) :
    ∀ᵐ z ∂law n, form n w z ≠ t := by
  have pos (u : ι → ℝ) (hu : 0 < u j) (s : ℝ) :
      ∀ᵐ z ∂law n, form n u z ≠ s := by
    rw [form_eq]
    exact level_null _ ⟨j, 0, hn⟩ hu s
  rcases hw.lt_or_gt with h | h
  · filter_upwards [pos (-w) (neg_pos.mpr h) (-t)] with z hz
    simpa only [form, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, ne_eq,
      neg_inj] using hz
  · exact pos w h t

variable [DecidableEq ι]

theorem erase_level_null (hn : 0 < n j) (hji : j ≠ i) (hw : w j ≠ 0) (t : ℝ) :
    ∀ᵐ z ∂law n, (∑ k ∈ Finset.univ.erase i, w k * block n k z) ≠ t := by
  let u := fun k => if k = i then 0 else w k
  have hu : u j ≠ 0 := by simpa [u, hji] using hw
  filter_upwards [signed_level_null hn hu t] with z hz
  have he : form n u z = ∑ k ∈ Finset.univ.erase i, w k * block n k z := by
    unfold form
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), show u i = 0 by simp [u],
      zero_mul, add_zero]
    exact Finset.sum_congr rfl fun k hk => by simp [u, (Finset.mem_erase.mp hk).1]
  rwa [← he]

-- Expand Joint.a and Joint.b so the measure argument is independent of the
-- integral representation. Both use the full product law.
local notation "cutX" => fun (n : ι → ℕ) (i : ι) (x : ℝ) (z : BlockCoord n → ℝ) =>
  x - ∑ k ∈ Finset.univ.erase i, block n k z
local notation "cutY" => fun (n : ι → ℕ) (w : ι → ℝ) (i : ι) (y : ℝ) (z : BlockCoord n → ℝ) =>
  (y - ∑ k ∈ Finset.univ.erase i, w k * block n k z) / w i

theorem switch_iff (hi : w i ≠ 0) (x y : ℝ) (z : BlockCoord n → ℝ) :
    (cutX) n i x z = (cutY) n w i y z ↔
      (∑ k ∈ Finset.univ.erase i, (w k - w i) * block n k z) = y - w i * x := by
  simp only [eq_div_iff hi, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  constructor <;> intro h <;> linarith

section Multiple
variable [Nontrivial ι] (hn : ∀ k, 0 < n k) (hw : ∀ k, 0 < w k)
  (hinj : Function.Injective w)

include hn hw hinj in
theorem switch_null (i : ι) (x y : ℝ) :
    ∀ᵐ z ∂law n, (cutX) n i x z ≠ (cutY) n w i y z := by
  obtain ⟨j, hji⟩ := exists_ne i
  have hu : w j - w i ≠ 0 := sub_ne_zero.mpr (hinj.ne hji)
  filter_upwards [erase_level_null (w := fun k => w k - w i) (hn j) hji hu
    (y - w i * x)] with z hz
  exact fun he => hz ((switch_iff (hw i).ne' x y z).mp he)

include hn in
theorem a_null (i : ι) (x : ℝ) : ∀ᵐ z ∂law n, (cutX) n i x z ≠ 0 := by
  obtain ⟨j, hji⟩ := exists_ne i
  filter_upwards [erase_level_null (w := fun _ => 1) (hn j) hji one_ne_zero x] with z hz
  simp only [one_mul] at hz
  exact sub_ne_zero.mpr (Ne.symm hz)

include hn hw in
theorem b_null (i : ι) (y : ℝ) : ∀ᵐ z ∂law n, (cutY) n w i y z ≠ 0 := by
  obtain ⟨j, hji⟩ := exists_ne i
  filter_upwards [erase_level_null (hn j) hji (hw j).ne' y] with z hz
  exact div_ne_zero (sub_ne_zero.mpr (Ne.symm hz)) (hw i).ne'

include hn hw hinj in
theorem regular_ae (i : ι) (x y : ℝ) :
    ∀ᵐ z ∂law n, (cutX) n i x z ≠ (cutY) n w i y z ∧
      (cutX) n i x z ≠ 0 ∧ (cutY) n w i y z ≠ 0 :=
  (switch_null hn hw hinj i x y).and ((a_null hn i x).and (b_null hn hw i y))

end Multiple

section Single
variable [Subsingleton ι] {x y : ℝ}

theorem one_switch_iff (hi : 0 < w i) (x y : ℝ) (z : BlockCoord n → ℝ) :
    (cutX) n i x z = (cutY) n w i y z ↔ y = w i * x := by
  rw [switch_iff hi.ne']
  have he : Finset.univ.erase i = ∅ := by
    ext j
    simp [Subsingleton.elim j i]
  rw [he, Finset.sum_empty, eq_comm, sub_eq_zero]

theorem one_regular_ae (hi : 0 < w i) (hx : 0 < x) (hy : 0 < y) (hne : y ≠ w i * x) :
    ∀ᵐ z ∂law n, (cutX) n i x z ≠ (cutY) n w i y z ∧
      (cutX) n i x z ≠ 0 ∧ (cutY) n w i y z ≠ 0 := by
  have he : Finset.univ.erase i = ∅ := by
    ext j
    simp [Subsingleton.elim j i]
  filter_upwards with z
  refine ⟨fun h => hne ((one_switch_iff hi x y z).mp h), ?_⟩
  simp only [he, Finset.sum_empty, sub_zero]
  exact ⟨hx.ne', (div_pos hy hi).ne'⟩

end Single
end Rerandomization.Gaussian.Joint
