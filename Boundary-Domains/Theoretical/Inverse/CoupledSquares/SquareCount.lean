import Statement.Inverse.CoupledSquares.SquareList
import Mathlib.Algebra.BigOperators.Intervals

/-! # Counting the ordered pairs of copies and their joint tests -/

noncomputable section
namespace BoundaryDomains.Coupled

open Matrix Finset Forms Reader Pauli
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V : Type} {d r n : ℕ} {A B C D P Q : Square d}
variable {s t : Bool} {δ z : ℝ}
variable {F : Coeff} {i j : Fin r} {q q' : Context r} {c e : Cell} {v : Label r}

theorem count_pairs (r : ℕ) : Fintype.card (Pair r) = Nat.choose r 2 := by
  unfold Pair
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i),Finset.sum_range_id,Nat.choose_two_right]

theorem count_contexts (r : ℕ) : Fintype.card (Context r) = quota r := by
  have hp : Fintype.card Prompt = 6 := by decide
  unfold Context
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,
    Fintype.card_fin,count_pairs,hp]
  have ha : Fintype.card Answer = 4 := by decide
  rw [ha,quota]
  ring

theorem count_vertices (r : ℕ) : Fintype.card (Node r) = 4*quota r := by
  unfold Node
  rw [Fintype.card_prod,count_contexts,show Fintype.card Answer = 4 by decide,mul_comm]

theorem pair_link (h : i < j) (a b : Answer) :
    ∃ q : Context r, left q = corner i a ∧ right q = corner j b := by
  let p : Pair r := ⟨j,⟨i.val,h⟩⟩
  exact ⟨.inr (p,a,b),rfl,rfl⟩

end BoundaryDomains.Coupled
