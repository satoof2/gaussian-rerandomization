import Rerandomization.OriginalMain

open MeasureTheory ProbabilityTheory Matrix Set Rerandomization Rerandomization.Gaussian
open scoped SpectralMap Classical

#print original_main_theorem
#print original_trace_corollary
#print Original.Feasible
#print Original.loss
#print Original.K
#print Original.mu
#print Original.worst
#print Original.ratios
#print Original.ratio
#print Duality.mean
#print SpectralMap.ofPosDef
#print SpectralMap.family
#print SpectralMap.region
#print SpectralMap.Regimes
#print SpectralMap.Minimum
#print SpectralMap.CenteredMinimum
#print FloorChoice
#print FloorModel.mp
#print FloorModel.q
#print MomentBoundary.C
#print MomentBoundary.density
#print Gaussian.V
#print Gaussian.directions
#print Gaussian.covariance
#print Gaussian.AllFeasible
#check SpectralMap.worst_eq_maxEigenvalue
#check SpectralMap.region_level
#check all_duality
#check Duality.decomposition
#check ShiftedQuantile.decomposition
#check shift_lt
#check all_decomposition
#check floor_dual_max
#print axioms original_main_theorem
#print axioms original_trace_corollary

namespace Audit
variable {d : ℕ} [NeZero d] {S : Matrix (Fin d) (Fin d) ℝ} {p t : ℝ}
  (hS : S.PosDef) (hp : p ∈ Ioo (0:ℝ) 1)

local notation "B" => SpectralMap.ofPosDef hS
local notation "D" => SpectralMap.family (SpectralMap.ofPosDef hS) hp

theorem radial : MomentBoundary.C d (D).q = p ∧
    (D).mp = MomentBoundary.C (d+2) (D).q / p := by
  have hd : (D).dim = d := (B).dim
  have eq := (main_theorem (B).hn (B).hw hp).quantile
  change MomentBoundary.C (D).dim (D).q = p at eq
  rw [hd] at eq
  refine ⟨eq, ?_⟩
  unfold FloorModel.mp
  rw [hd]
  rfl

theorem below (ht : t < (D).mp) :
    ¬ ∃ C, MeasurableSet C ∧ (multivariateGaussian 0 S).real C = p ∧
      Original.worst S p C ≤ t :=
  fun h => ht.not_ge (((original_main_theorem hS hp t).1.feasible t).mp h)

theorem bottom :
    (∃ C, Original.Feasible S p (D).mp C) ∧
    ∀ C, MeasurableSet C → (multivariateGaussian 0 S).real C = p →
      (Original.worst S p C ≤ (D).mp ↔
        C =ᵐ[multivariateGaussian 0 S] {y | y.ofLp ⬝ᵥ (S⁻¹ *ᵥ y.ofLp) ≤ (D).q}) := by
  have r := (original_main_theorem hS hp (D).mp).1
  exact ⟨(r.feasible _).mpr le_rfl, fun C ha hm => (r.bottom C ha hm).trans
    (by rw [r.mahalanobis])⟩

theorem interior (ht : t ∈ Ioo (D).mp ((D).M (D).a)) :
    ∃ c ∈ Ioo (D).a (D).b, (B).Minimum hp t c ∧ (D).M c = t ∧
      ∀ z ∈ Icc (D).a (D).b, (D).M z = t → z = c := by
  obtain ⟨c, h⟩ := (original_main_theorem hS hp t).2 ht.1.le
  exact ⟨c, (h.choice.interior ht).1, h, h.choice.active ht.2.le, (h.choice.interior ht).2⟩

theorem upper (ht : (D).M (D).a ≤ t) :
    (B).Minimum hp t (D).a ∧
    (t = (D).M (D).a → Original.worst S p ((B).region hp (D).a) = t) ∧
    ((D).M (D).a < t → Original.worst S p ((B).region hp (D).a) < t) := by
  obtain ⟨r, f⟩ := original_main_theorem hS hp t
  obtain ⟨c, h⟩ := f (r.endpoints.2.trans ht)
  rw [h.choice.upper ht] at h
  exact ⟨h, fun e => h.active e.le, h.slack⟩

theorem both (ht : (D).mp ≤ t) :
    ∃ U, Original.Feasible S p t U ∧ (Original.K S p U).trace = Original.loss S p U ∧
    ∀ C, MeasurableSet C → (multivariateGaussian 0 S).real C = p →
      Original.worst S p C ≤ t →
      (Original.loss S p C = Original.loss S p U ↔ C =ᵐ[multivariateGaussian 0 S] U) ∧
      ((Original.K S p C).trace = Original.loss S p U ↔ C =ᵐ[multivariateGaussian 0 S] U) ∧
      (Original.mu S p C ≠ 0 → Original.loss S p U < Original.loss S p C ∧
        Original.loss S p U < (Original.K S p C).trace) := by
  obtain ⟨c, h⟩ := original_trace_corollary hS hp t ht
  refine ⟨_, h.minimum.feasible, h.attained, fun C ha hm hv => ?_⟩
  have hf : Original.Feasible S p t C := ⟨ha, hm, hv⟩
  have hl := h.minimum.loss C hf
  have hk := h.trace C hf
  refine ⟨hl.2, hk.2, fun hn => ?_⟩
  have hs := (h.strong C hf).1
  have lt := (lt_add_of_pos_right _ (sq_pos_of_pos (norm_pos_iff.mpr hn))).trans_le hs
  exact ⟨lt, hk.1.lt_of_ne fun e => lt.ne' (hl.2.mpr (hk.2.mp e.symm))⟩

theorem diagonal_count (v : Fin d → ℝ) (h : (diagonal v).PosDef) :
    (SpectralMap.ofPosDef h).k = (Finset.univ.image v).card := by
  change (Finset.univ.image h.1.eigenvalues).card = _
  have he : Set.range h.1.eigenvalues = Set.range v :=
    h.1.spectrum_real_eq_range_eigenvalues.symm.trans (spectrum_diagonal v)
  congr 1
  ext x
  simpa [Set.mem_range] using Set.ext_iff.mp he x

theorem one_dim {S₁ : Matrix (Fin 1) (Fin 1) ℝ} (h : S₁.PosDef) :
    (SpectralMap.ofPosDef h).k = 1 := by
  let f := h.1.eigenvalues
  change (Finset.univ.image f).card = 1
  have he : Finset.univ.image f = {f 0} := by
    ext x
    simp
  rw [he, Finset.card_singleton]

theorem isotropic (r : ℝ) (hr : 0 < r) :
    let h : (diagonal (fun _ : Fin d => r)).PosDef := posDef_diagonal_iff.mpr (fun _ => hr)
    let b := SpectralMap.ofPosDef h
    (b.family hp).M (b.family hp).a = (b.family hp).mp ∧
      b.region hp (b.family hp).a = b.region hp (b.family hp).b := by
  intro h b
  apply (original_main_theorem h hp 0).1.isotropic
  rw [diagonal_count _ h]
  rw [Finset.image_const Finset.univ_nonempty, Finset.card_singleton]

def v3 (i : Fin 3) : ℝ := if i = 0 then 2 else 1
theorem repeated :
    let h : (diagonal v3).PosDef := posDef_diagonal_iff.mpr (by intro i; unfold v3; split <;> norm_num)
    let b := SpectralMap.ofPosDef h
    let f := b.family hp
    b.k = 2 ∧ (∃ j, 1 < b.n j) ∧ f.mp < f.M f.a ∧
      ∃ c ∈ Ioo f.a f.b, b.Minimum hp ((f.mp + f.M f.a)/2) c := by
  intro h b f
  have hk : b.k = 2 := by
    rw [show b = SpectralMap.ofPosDef h from rfl, diagonal_count _ h]
    have he : Finset.univ.image v3 = {1, 2} := by
      ext x
      simp [Fin.exists_fin_succ, v3, or_comm, eq_comm]
    rw [he]
    norm_num
  have hr : ∃ j, 1 < b.n j := by
    by_contra! he
    have hle := Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)
    rw [b.dim] at hle
    simp [hk] at hle
  have hg : f.mp < f.M f.a := ((original_main_theorem h hp 0).1.anisotropic hk.ge).1
  obtain ⟨c, hc, ho, _⟩ := interior h hp (show (f.mp + f.M f.a)/2 ∈ Ioo f.mp (f.M f.a) from
    ⟨by linarith, by linarith⟩)
  exact ⟨hk, hr, hg, c, hc, ho⟩
end Audit

#print axioms Audit.radial
#print axioms Audit.below
#print axioms Audit.bottom
#print axioms Audit.interior
#print axioms Audit.upper
#print axioms Audit.both
#print axioms Audit.diagonal_count
#print axioms Audit.one_dim
#print axioms Audit.isotropic
#print axioms Audit.v3
#print axioms Audit.repeated

#print SpectralMap
#print axioms Rerandomization.Gaussian.SpectralMap
#print Gaussian.AllOptimum
#print Gaussian.dualValues
#print Duality.gap
#print Duality.bound
#print Gaussian.model
#check Gaussian.form_quantile_unique
#check Gaussian.map_law
#check Gaussian.ae_preimage_iff
#check Gaussian.shift_mean_eq_iff
#check Gaussian.form_shift_lt
#check Gaussian.all_trace_bounds
#check Gaussian.all_floor_compare
#check Gaussian.floor_attains
#check Gaussian.floor_saturation
