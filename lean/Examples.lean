import Rerandomization.JointVariance

open Rerandomization Rerandomization.Gaussian Rerandomization.Gaussian.Joint
open MomentBoundary Set
namespace JointExamples

noncomputable def n (_ : Fin 3) := 1
noncomputable def w (i : Fin 3) : ℝ := i.val + 1

theorem nodes (y : ℝ) (hy : 0 < y) :
    Recovery n w 1 y ∧ (∀ i, Boundary n w 1 y i) ∧ RegularOn n w (Ioi 0 ×ˢ Ioi 0) := by
  apply joint_variance (fun _ => Nat.zero_lt_one) (fun i => by unfold w; positivity) one_pos hy
  intro i j h
  unfold w at h
  exact Fin.ext (by exact_mod_cast add_right_cancel h)

-- Lower, interior and upper eigenvalue rays, then both redundant regimes.
example : Boundary n w 1 1 0 := (nodes 1 one_pos).2.1 _
example : Boundary n w 1 2 1 := (nodes 2 (by norm_num)).2.1 _
example : Boundary n w 1 3 2 := (nodes 3 (by norm_num)).2.1 _
example : Recovery n w 1 (1/2) := (nodes _ (by norm_num)).1
example : Recovery n w 1 4 := (nodes _ (by norm_num)).1

theorem redundant : A n w 1 (1/2) = {z | form n w z ≤ 1/2} ∧ A n w 1 4 = {z | X n z ≤ 1} := by
  have bounds (z : BlockCoord n → ℝ) : X n z ≤ form n w z ∧ form n w z ≤ 3 * X n z := by
    have h (i : Fin 3) : 0 ≤ block n i z := Finset.sum_nonneg fun _ _ => sq_nonneg _
    norm_num [X, form, Fin.sum_univ_succ, w]
    constructor <;> linarith [h 0, h 1, h 2]
  constructor
  · ext z
    exact and_iff_right_of_imp fun hz => (bounds z).1.trans (hz.trans (by norm_num))
  · ext z
    exact and_iff_left_of_imp fun hz => (bounds z).2.trans (by linarith)

noncomputable def m (_ : Unit) := 1
noncomputable def u (_ : Unit) := (2 : ℝ)

example : v m u 1 2 () = C 3 1 / C 1 1 := by
  simpa [m,u] using (one_variance (n := m) (w := u) (fun _ => Nat.zero_lt_one)
    (fun _ => by norm_num [u]) one_pos (show (0:ℝ) < 2 by norm_num) ()).2.1

example : Boundary m u 1 1 () ∧ Boundary m u 1 3 () := by
  constructor <;> apply one_boundary (fun _ => Nat.zero_lt_one) (fun _ => by norm_num [u])
    <;> norm_num [u]

end JointExamples

namespace JointExamples
-- Check the original probability normalization without the conditional integral representation.
example : F n w 1 4 = C 3 1 := by
  unfold F
  rw [redundant.2]
  simpa [n, X] using radial_mass (n := n) (fun _ => Nat.zero_lt_one) 1 zero_le_one

example : F m u 1 2 = C 1 1 ∧ G m u () 1 2 = J 1 1 := by
  have hn : 0 < m () := Nat.zero_lt_one
  have hw : 0 < u () := by norm_num [u]
  rw [F_eq hn hw, G_eq hn hw]
  norm_num [a, b, Xminus, Yminus, m, u, MomentBoundary.cap]

end JointExamples
