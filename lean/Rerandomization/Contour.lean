import Rerandomization.Optimality
import Rerandomization.ContourCalculus

open Set Filter Topology
noncomputable section

namespace Rerandomization.Contour

variable {x L V : ℝ → ℝ} {a c τ p : ℝ} {F : ℝ × ℝ → ℝ}
    {ι : Type} [Fintype ι] {lam : ι → ℝ} {G : ι → ℝ × ℝ → ℝ}

theorem exists_optimal (knots : Finset ℝ) (hx : ContinuousOn x (Icc a c))
    (hl : ContinuousOn L (Icc a c)) (hv : ContinuousOn V (Icc a c))
    (hd : ∀ z ∈ Ioo a c, z ∉ knots → deriv x z < 0 ∧ 0 < deriv L z)
    (hne : (feasible a c τ V).Nonempty) :
    ∃ z, IsLeast (feasible a c τ V) z ∧ (∀ w ∈ feasible a c τ V, x w ≤ x z) ∧
      ∀ w ∈ feasible a c τ V, L z ≤ L w := by
  have hc : IsCompact (feasible a c τ V) :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_le hv continuousOn_const)
      (fun _ hw => hw.1)
  obtain ⟨z, hz⟩ := hc.exists_isLeast hne
  obtain ⟨hx', hl'⟩ := directions knots hx hl hd
  have largest : ∀ w ∈ feasible a c τ V, x w ≤ x z :=
    fun _ hw => hx'.antitoneOn hz.1.1 hw.1 (hz.2 hw)
  refine ⟨z, hz, largest, ?_⟩
  exact (optimal_of_largest_feasible (fun w => w ∈ feasible a c τ V) x L
    (fun _ _ hu hw h => hl'.monotoneOn hw.1 hu.1 ((hx'.le_iff_ge hu.1 hw.1).mp h))
    z hz.1 largest).2

/-- Analytic inputs at one point away from the knots. The boundary sums
specify the derivatives. The positive deficit uses the mass near the smallest eigenspace. -/
structure Regular (F : ℝ × ℝ → ℝ) (G : ι → ℝ × ℝ → ℝ) (lam : ι → ℝ)
    (x : ℝ → ℝ) (p z : ℝ) where
  fx : ℝ
  fy : ℝ
  T : ι → ℝ
  S : ι → ℝ
  xpos : 0 < x z
  fypos : 0 < fy
  radial : 0 < fx + z * fy
  branch : DifferentiableAt ℝ x z
  level : ∀ᶠ r in 𝓝 z, F (x r, r * x r) = p
  prob : PartialData F (x z, z * x z) fx fy
  moments : ∀ i, PartialData (G i) (x z, z * x z) (T i) (S i)
  boundary : ∑ i, lam i * S i = z * x z * fy
  deficit : 0 < z * x z * fx - ∑ i, lam i * T i

theorem optimal_on_contour (knots : Finset ℝ) (hp : 0 < p)
    (hx : ContinuousOn x (Icc a c)) (hl : ContinuousOn (loss lam G p x) (Icc a c))
    (hv : ContinuousOn V (Icc a c))
    (hreg : ∀ z ∈ Ioo a c, z ∉ knots → Regular F G lam x p z)
    (hne : (feasible a c τ V).Nonempty) :
    ∃ z, IsLeast (feasible a c τ V) z ∧ (∀ w ∈ feasible a c τ V, x w ≤ x z) ∧
      ∀ w ∈ feasible a c τ V, loss lam G p x z ≤ loss lam G p x w := by
  refine exists_optimal knots hx hl hv ?_ hne
  intro r hr hnot
  let d := hreg r hr hnot
  obtain ⟨dx, dy⟩ := thresholds d.branch d.prob d.level d.radial
  exact interior_signs dx (loss_deriv d.moments dx dy d.boundary)
    d.xpos d.fypos d.radial hp d.deficit

end Rerandomization.Contour
