module

public import Rerandomization.AllDuality

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Rerandomization.Gaussian
open Duality Calibration

variable {ι : Type} [Fintype ι] [Nonempty ι] {n : ι → ℕ} {w u : ι → ℝ} {p : ℝ}
    (hn : ∀ i, 0 < n i) (hw : ∀ i, 0 < w i) (hu : ∀ i, 0 < u i) (hp : p ∈ Ioo (0:ℝ) 1)

def formThreshold (hn : ∀ i, 0 < n i) (hw : ∀ i, 0 < w i) (hp : p ∈ Ioo (0:ℝ) 1) :=
  (quantile hn hw hp).choose

def formEvent (hn : ∀ i, 0 < n i) (hw : ∀ i, 0 < w i) (hp : p ∈ Ioo (0:ℝ) 1) :=
  {z | form n w z ≤ formThreshold hn hw hp}

theorem formThreshold_pos : 0 < formThreshold hn hw hp :=
  (quantile hn hw hp).choose_spec.1

theorem formEvent_quantile :
    Quantile (law n) (form n w) (formEvent hn hw hp) (formThreshold hn hw hp) p := by
  have hc : Continuous (form n w) := by rw [form_eq]; exact continuous_Q _
  exact ⟨hp.1, measurableSet_le hc.measurable measurable_const,
    (quantile hn hw hp).choose_spec.2, fun _ => Iff.rfl⟩

theorem formEvent_scale {r : ℝ} (hr : 0 < r) (h : ∀ i, w i = r * u i) :
    formThreshold hn hw hp = r * formThreshold hn hu hp ∧
      formEvent hn hw hp = formEvent hn hu hp := by
  have q := formEvent_quantile hn hu hp
  refine form_quantile_unique hn hw (formEvent_quantile hn hw hp)
    ⟨q.pos, q.measurable, q.mass, ?_⟩
  intro z
  have he : form n w z = r * form n u z := by
    simp only [form, h, Finset.mul_sum, mul_assoc]
  rw [q.level, he, mul_le_mul_iff_right₀ hr]


theorem formEvent_open_gap (i : ι)
    (hlt : formThreshold hn hw hp / w i < formThreshold hn hu hp / u i) :
    ∃ U, IsOpen U ∧ U.Nonempty ∧ U ⊆ formEvent hn hu hp \ formEvent hn hw hp := by
  classical
  obtain ⟨r,hr,hs⟩ := exists_between hlt
  obtain ⟨z,hz⟩ := block_axis hn i r ((div_pos (formThreshold_pos hn hw hp) (hw i)).trans hr)
  have he (v : ι → ℝ) : form n v z = r * v i := by
    simp [form, block, hz, mul_ite, mul_comm]
  have hc (v : ι → ℝ) : Continuous (form n v) := by rw [form_eq]; exact continuous_Q _
  refine ⟨{x | formThreshold hn hw hp < form n w x} ∩ {x | form n u x < formThreshold hn hu hp},
    (isOpen_lt continuous_const (hc w)).inter (isOpen_lt (hc u) continuous_const), ⟨z, ?_, ?_⟩,
    ?_⟩
  · exact (div_lt_iff₀ (hw i)).mp hr |>.trans_eq (he w).symm
  · exact (he u).trans_lt ((lt_div_iff₀ (hu i)).mp hs)
  · intro t ht
    simp only [mem_inter_iff, mem_ofPred_eq] at ht
    simp only [mem_sdiff, formEvent, mem_ofPred_eq]
    exact ⟨ht.2.le, ht.1.not_ge⟩

theorem formEvent_radius_le (he : formEvent hn hw hp =ᵐ[law n] formEvent hn hu hp) (i : ι) :
    formThreshold hn hu hp / u i ≤ formThreshold hn hw hp / w i := by
  by_contra! hlt
  obtain ⟨U,ho,hne,hsub⟩ := formEvent_open_gap hn hw hu hp i hlt
  have : (law n).IsOpenPosMeasure := product_support
  have hs : U ⊆ symmDiff (formEvent hn hw hp) (formEvent hn hu hp) :=
    fun z hz => mem_symmDiff.mpr (.inr (hsub hz))
  exact ((ho.measure_pos _ hne).trans_le (measure_mono hs)).ne
    (measure_symmDiff_eq_zero_iff.mpr he).symm

theorem formEvent_normalized (he : formEvent hn hw hp =ᵐ[law n] formEvent hn hu hp) (i : ι) :
    w i / formThreshold hn hw hp = u i / formThreshold hn hu hp := by
  have h := le_antisymm (formEvent_radius_le hn hu hw hp he.symm i)
    (formEvent_radius_le hn hw hu hp he i)
  simpa only [inv_div] using congrArg Inv.inv h

theorem formEvent_ae_iff :
    formEvent hn hw hp =ᵐ[law n] formEvent hn hu hp ↔
      ∃ r : ℝ, 0 < r ∧ ∀ i, w i = r * u i := by
  constructor
  · intro he
    have ht := formThreshold_pos hn hw hp
    have hs := formThreshold_pos hn hu hp
    refine ⟨_, div_pos ht hs, fun i => ?_⟩
    rw [div_mul_eq_mul_div, eq_div_iff hs.ne']
    exact ((div_eq_div_iff ht.ne' hs.ne').mp (formEvent_normalized hn hw hu hp he i)).trans
      (mul_comm _ _)
  · rintro ⟨r, hr, h⟩
    rw [(formEvent_scale hn hw hu hp hr h).2]

theorem formEvent_floor (c : ℝ) :
    formEvent hn (fun i => (hw i).trans_le (le_max_left (w i) c)) hp = (model hn hw hp).B c := by
  have h := floor_quantile hn hw hp c
  have he : w + multiplier w c = fun i => max (w i) c := funext (fun i => weight_eq w c i)
  rw [he] at h
  exact (form_quantile_unique hn (fun i => (hw i).trans_le (le_max_left (w i) c))
    (formEvent_quantile _ _ _) h).2

theorem formEvent_floor_iff (c : ℝ) :
    formEvent hn hu hp =ᵐ[law n] (model hn hw hp).B c ↔
      ∃ r : ℝ, 0 < r ∧ ∀ i, u i = r * max (w i) c := by
  rw [← formEvent_floor hn hw hp, formEvent_ae_iff]


theorem form_quantile_ae_iff {B D : Set (BlockCoord n → ℝ)} {t s : ℝ}
    (h : Quantile (law n) (form n w) B t p) (k : Quantile (law n) (form n u) D s p)
    (hp : p ∈ Ioo (0:ℝ) 1) (hn : ∀ i, 0 < n i) (hw : ∀ i, 0 < w i) (hu : ∀ i, 0 < u i) :
    B =ᵐ[law n] D ↔ ∃ r : ℝ, 0 < r ∧ ∀ i, w i = r * u i := by
  rw [(form_quantile_unique hn hw h (formEvent_quantile hn hw hp)).2,
    (form_quantile_unique hn hu k (formEvent_quantile hn hu hp)).2, formEvent_ae_iff]

theorem formEvent_lower :
    formEvent hn hw hp = (model hn hw hp).B (model hn hw hp).a := by
  let c := (model hn hw hp).a
  exact (formEvent_scale hn hw (fun i => (hw i).trans_le (le_max_left (w i) c)) hp
    one_pos (fun i => by
      have h : c ≤ w i := (model hn hw hp).lower i
      rw [one_mul, max_eq_left h])).2.trans (formEvent_floor hn hw hp c)

theorem formEvent_upper :
    formEvent hn (w := fun _ => 1) (fun _ => one_pos) hp =
      (model hn hw hp).B (model hn hw hp).b := by
  let c := (model hn hw hp).b
  have hc : 0 < c := hw (model hn hw hp).hi
  refine Eq.trans ?_ (formEvent_floor hn hw hp c)
  exact (formEvent_scale hn (fun _ => one_pos)
    (fun i => (hw i).trans_le (le_max_left (w i) c)) hp (inv_pos.mpr hc)
    (fun i => by
      have h : w i ≤ c := (model hn hw hp).upper i
      rw [max_eq_right h, inv_mul_cancel₀ hc.ne'])).2

theorem formEvent_one [Subsingleton ι] : formEvent hn hw hp = formEvent hn hu hp := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine (formEvent_scale hn hw hu hp (div_pos (hw i) (hu i)) ?_).2
  intro j
  rw [Subsingleton.elim j i, div_mul_cancel₀ _ (hu i).ne']

end Rerandomization.Gaussian
