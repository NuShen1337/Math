import Statement.Inverse.PauliPairs.PairData
import Theoretical.Inverse.SignRepair.SignBasics

/-! # The coordinate flip action on a basis indexed by bit strings -/

noncomputable section
namespace BoundaryDomains.Pauli

open Matrix Finset Forms Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V : Type} {d r n : ℕ} {A B C D P Q : Square d}
variable {s t : Bool} {δ z : ℝ}

theorem partner_symmetric (i j : V × Bool) : partner i j = partner j i := by
  simp only [partner,decide_eq_decide]
  exact and_congr eq_comm ne_comm

theorem partner_self (i : V × Bool) : partner i i = false := by simp [partner]

theorem toggle_twice (i : V) (x : Bits V) : toggle i (toggle i x) = x := by
  funext j
  by_cases h : i = j <;> simp [toggle,h]

theorem toggle_commute (i j : V) (x : Bits V) : toggle i (toggle j x) = toggle j (toggle i x) := by
  funext k
  by_cases hi : i = k <;> by_cases hj : j = k <;> simp [toggle,hi,hj]

variable [Fintype V]

theorem bit_change (i j : V) (x : Fin (size V)) :
    bit i (change j x) = if j = i then !(bit i x) else bit i x := by
  simp [bit,change,toggle]

theorem change_twice (i : V) (x : Fin (size V)) : change i (change i x) = x := by
  simp [change,toggle_twice]

theorem change_iff (i : V) (x y : Fin (size V)) : change i x = y ↔ change i y = x := by
  constructor <;> rintro rfl <;> exact change_twice _ _

theorem change_commute (i j : V) (x : Fin (size V)) : change i (change j x) = change j (change i x) := by
  simp only [change,Equiv.symm_apply_apply,toggle_commute i j]

theorem move_apply (i : V) (A : Square (size V)) (x y : Fin (size V)) :
    (move i * A) x y = A (change i x) y := by
  simp [move,Matrix.mul_apply]

theorem move_right (i : V) (A : Square (size V)) (x y : Fin (size V)) :
    (A * move i) x y = A x (change i y) := by
  simp only [move,Matrix.mul_apply,Matrix.of_apply,change_iff i _ y]
  simp

end BoundaryDomains.Pauli
