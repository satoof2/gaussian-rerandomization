module

public import Rerandomization.Gaussian
public import Rerandomization.Main
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Real
namespace Rerandomization.Gaussian
open MomentBoundary

variable {ι : Type} [Fintype ι] {n : ι → ℕ}

theorem sum_block (x : BlockCoord n → ℝ) :
    ∑ i, block n i x = ∑ j : BlockCoord n, x j ^ 2 := by
  rw [Fintype.sum_sigma]
  rfl

theorem card_coord (n : ι → ℕ) :
    Fintype.card (BlockCoord n) = ∑ i, n i := by
  simp [BlockCoord, Fintype.card_sigma]

private def joint (x : ι → ℝ) := ∏ i, gaussianPDFReal 0 1 (x i)

private lemma joint_nn (x : ι → ℝ) : 0 ≤ joint x :=
  Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _

private lemma product_density :
    Ellipsoid.iid standard ι = volume.withDensity (fun x => ENNReal.ofReal (joint x)) := by
  apply Measure.pi_eq
  intro s hs
  have hi : Integrable (joint (ι := ι)) volume :=
    Integrable.fintype_prod (f := fun _ => gaussianPDFReal 0 1)
      (fun _ => integrable_gaussianPDFReal _ _)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal hi.restrict (ae_of_all _ joint_nn)]
  change ENNReal.ofReal (∫ x in univ.pi s, joint x ∂Measure.pi (fun _ => volume)) = _
  rw [Measure.restrict_pi_pi]
  unfold joint
  rw [integral_fintype_prod_eq_prod (f := fun _ => gaussianPDFReal 0 1),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (gaussianPDFReal_nonneg _ _))]
  exact Finset.prod_congr rfl fun i _ => (gaussianReal_apply_eq_integral 0 one_ne_zero _).symm

private def factor (d : ℕ) := (√(2 * π))⁻¹ ^ d

private lemma joint_eq (x : ι → ℝ) :
    joint x = factor (Fintype.card ι) * exp (-(∑ i, x i ^ 2) / 2) := by
  simp only [joint, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, ← Real.exp_sum, ← Finset.sum_div,
    Finset.sum_neg_distrib, factor]

private lemma polar [Nonempty ι] (g : ℝ → ℝ) :
    (∫ x : ι → ℝ, g (∑ i, x i ^ 2) ∂Ellipsoid.iid standard ι) =
      (Fintype.card ι : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ ι) 1) *
      ∫ y in Ioi (0 : ℝ), y ^ (Fintype.card ι - 1) *
        (factor (Fintype.card ι) * exp (-(y ^ 2) / 2) * g (y ^ 2)) := by
  have hm : Measurable (joint (ι := ι)) := by
    simp_rw [show joint (ι := ι) = _ from funext joint_eq]
    fun_prop
  rw [product_density, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  let f := fun y : ℝ => factor (Fintype.card ι) * exp (-(y ^ 2) / 2) * g (y ^ 2)
  have h := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ ι)) f
  rw [← (PiLp.volume_preserving_toLp ι).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding] at h
  simp only [f, EuclideanSpace.real_norm_sq_eq, finrank_euclideanSpace,
    nsmul_eq_mul, smul_eq_mul, ← mul_assoc] at h
  simp only [ENNReal.toReal_ofReal (joint_nn _)]
  simp only [joint_eq, smul_eq_mul, ← mul_assoc]
  exact h

private lemma gamma_integral {d : ℕ} (hd : 0 < d) (g : ℝ → ℝ) :
    (∫ x, g x ∂gammaMeasure (d / 2) (1 / 2)) =
      ∫ x in Ioi (0 : ℝ), density d x * g x := by
  have hp : 0 < (d : ℝ) / 2 := by positivity
  unfold gammaMeasure gammaPDF
  rw [integral_withDensity_eq_integral_toReal_smul
    (measurable_gammaPDFReal _ _).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (gammaPDFReal_nonneg hp one_half_pos _), smul_eq_mul, density]
  rw [← integral_Ici_eq_integral_Ioi]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  simp [gammaPDFReal, show ¬ 0 ≤ x from hx]

private def ratio (d : ℕ) :=
  2 * ((1 / 2 : ℝ) ^ ((d : ℝ) / 2) / Gamma (d / 2)) / factor d

private lemma gamma_polar {d : ℕ} (hd : 0 < d) (g : ℝ → ℝ) :
    (∫ x, g x ∂gammaMeasure (d / 2) (1 / 2)) =
      ratio d * ∫ y in Ioi (0 : ℝ), y ^ (d - 1) *
        (factor d * exp (-(y ^ 2) / 2) * g (y ^ 2)) := by
  rw [gamma_integral hd, ← integral_comp_rpow_Ioi_of_pos (show (0:ℝ) < 2 by norm_num),
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  have h : 0 < y := hy
  have hp : y * (y ^ (2 : ℝ)) ^ ((d:ℝ) / 2 - 1) = y ^ (d - 1) := by
    rw [← Real.rpow_mul h.le, mul_comm, ← Real.rpow_natCast, ← Real.rpow_add_one h.ne',
      Nat.cast_sub hd, Nat.cast_one]
    congr 1
    ring
  have hf : factor d ≠ 0 := by unfold factor; positivity
  dsimp only
  rw [show (2:ℝ) - 1 = 1 by norm_num, Real.rpow_one, smul_eq_mul, density, gammaPDFReal,
    ite_eq_left (Real.rpow_nonneg h.le _), ← hp, ratio]
  norm_num [Real.rpow_ofNat]
  rw [show -(1 / 2 * y ^ 2) = -(y ^ 2) / 2 by ring]
  field_simp

/-- The two polar constants agree by testing against the constant function one. -/
private lemma normalize [Nonempty ι] :
    (Fintype.card ι : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ ι) 1) =
      ratio (Fintype.card ι) := by
  have hd := Fintype.card_pos (α := ι)
  let := isProbabilityMeasure_gammaMeasure
    (show 0 < (Fintype.card ι : ℝ) / 2 by positivity) one_half_pos
  have a := polar (ι := ι) (fun _ => 1)
  have b := gamma_polar hd (fun _ => 1)
  rw [integral_const, probReal_univ, one_smul] at a b
  exact mul_right_cancel₀ (right_ne_zero_of_mul (a.symm.trans_ne one_ne_zero)) (a.symm.trans b)

/-- Equality against all real test functions, including indicators. -/
theorem radial_integral [Nonempty ι] (hn : ∀ i, 0 < n i) (g : ℝ → ℝ) :
    (∫ x, g (∑ i, block n i x) ∂law n) =
      ∫ t, g t ∂gammaMeasure ((∑ i, n i : ℕ) / 2) (1 / 2) := by
  have hd : 0 < Fintype.card (BlockCoord n) := by
    rw [card_coord]
    exact Finset.sum_pos (fun i _ => hn i) Finset.univ_nonempty
  let := Fintype.card_pos_iff.mp hd
  simp_rw [sum_block, ← card_coord n]
  rw [polar, normalize, gamma_polar hd]

/-- The squared radius has the chi-square law with shape d/2 and rate 1/2. -/
theorem radial_map [Nonempty ι] (hn : ∀ i, 0 < n i) :
    (law n).map (fun x => ∑ i, block n i x) =
      gammaMeasure ((∑ i, n i : ℕ) / 2) (1 / 2) := by
  have hd : 0 < ∑ i, n i := Finset.sum_pos (fun i _ => hn i) Finset.univ_nonempty
  let := isProbabilityMeasure_gammaMeasure
    (show 0 < ((∑ i, n i : ℕ) : ℝ) / 2 by positivity) one_half_pos
  have hm : Measurable (fun x => ∑ i, block n i x) :=
    (continuous_finsetSum _ fun i _ => (continuous_block (n := n) i)).measurable
  ext s hs
  rw [Measure.map_apply hm hs]
  have h := radial_integral hn (s.indicator (fun _ => 1))
  change (∫ x, ((fun x => ∑ i, block n i x) ⁻¹' s).indicator (fun _ => (1:ℝ)) x ∂law n) = _ at h
  rw [integral_indicator (hm hs), integral_indicator hs, setIntegral_const,
    setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h

variable [Nonempty ι]

private lemma cut (hn : ∀ i, 0 < n i) (r : ℝ) (hr : 0 ≤ r) (g : ℝ → ℝ) :
    (∫ x in {x | ∑ i, block n i x ≤ r}, g (∑ i, block n i x) ∂law n) =
      ∫ t in (0:ℝ)..r, density (∑ i, n i) t * g t := by
  have hd : 0 < ∑ i, n i := Finset.sum_pos (fun i _ => hn i) Finset.univ_nonempty
  have hm := measurableSet_le
    (continuous_finsetSum Finset.univ fun i _ => continuous_block (n := n) i).measurable
    (measurable_const (a := r))
  rw [← integral_indicator hm, intervalIntegral.integral_of_le hr]
  have h := radial_integral hn ((Iic r).indicator g)
  rw [gamma_integral hd] at h
  refine h.trans ?_
  rw [← Ioi_inter_Iic, ← setIntegral_indicator measurableSet_Iic]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by by_cases ht : t ≤ r <;> simp [Set.indicator, ht]

theorem radial_mass (hn : ∀ i, 0 < n i) (r : ℝ) (hr : 0 ≤ r) :
    (law n).real {x | ∑ i, block n i x ≤ r} = C (∑ i, n i) r := by
  simpa only [setIntegral_const, smul_eq_mul, mul_one, C] using cut hn r hr (fun _ => 1)

theorem radial_moment (hn : ∀ i, 0 < n i) (r : ℝ) (hr : 0 ≤ r) :
    (∫ x in {x | ∑ i, block n i x ≤ r}, ∑ i, block n i x ∂law n) =
      J (∑ i, n i) r := by
  simpa only [J, q, mul_comm] using cut hn r hr (fun x => x)

theorem radial_shift (hn : ∀ i, 0 < n i) (r : ℝ) (hr : 0 ≤ r) :
    (∫ x in {x | ∑ i, block n i x ≤ r}, ∑ i, block n i x ∂law n) =
      ((∑ i, n i : ℕ) : ℝ) * C ((∑ i, n i) + 2) r := by
  rw [radial_moment hn r hr, ballMoment _ (Finset.sum_pos (fun i _ => hn i) Finset.univ_nonempty) r hr]

theorem radialLaw (D : FloorModel ι (law n)) (hn : D.n = n) (hR : D.R = block n) :
    D.RadialLaw := by
  have hp : ∀ i, 0 < n i := hn ▸ D.hn
  constructor
  · simpa only [FloorModel.X, FloorModel.dim, hn, hR] using radial_mass hp
  · simpa only [FloorModel.X, FloorModel.dim, hn, hR] using radial_moment hp

end Rerandomization.Gaussian
