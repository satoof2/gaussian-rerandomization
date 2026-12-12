namespace Rerandomization

variable {Design Threshold Loss : Type} [LE Threshold] [LE Loss]

/-- A candidate with largest feasible x minimizes L if L is antitone on the
feasible set. Existence and antitonicity are separate analytic obligations. -/
theorem optimal_of_largest_feasible
    (feasible : Design → Prop) (x : Design → Threshold) (L : Design → Loss)
    (decreasing : ∀ a b, feasible a → feasible b → x a ≤ x b → L b ≤ L a)
    (candidate : Design) (ok : feasible candidate)
    (largest : ∀ a, feasible a → x a ≤ x candidate) :
    feasible candidate ∧ ∀ a, feasible a → L candidate ≤ L a :=
  ⟨ok, fun a ha => decreasing a candidate ha ok (largest a ha)⟩

end Rerandomization
