import Statement.Foundations.GroupProgram.KeyData
import Theoretical.Inverse.Averages.GateEval

/-! # The two directions of literal root sharing -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Forms LocalRepair RankCost Program Short
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d n a b : ℕ} {F : Coeff} {t : ℝ}

theorem right_name (i : Fin 3) (x : Root Order) :
    key i (right Order x) = (i-1,left Order x) := by
  unfold key
  exact ite_eq_left rfl

theorem left_name (i : Fin 3) {x : Root Order} (hx : x ≠ 1) :
    key i (left Order x) = (i,left Order x) := by
  unfold key
  refine ite_eq_right (fun he => hx ?_)
  exact congrArg (fun g : K => Multiplicative.ofAdd g.x) he

theorem shared_name (b n : ℕ) (i : Fin 3) (x : Root Order) :
    item b n i (right Order x) = item b n (i-1) (left Order x) := by
  by_cases hx : x = 1
  · subst x
    simp [item]
  have hl : left Order x ≠ 1 :=
    fun he => hx (congrArg (fun g : K => Multiplicative.ofAdd g.x) he)
  have hr : right Order x ≠ 1 :=
    fun he => hx (congrArg (fun g : K => Multiplicative.ofAdd g.y) he)
  rw [item,item,dite_eq_right hr,dite_eq_right hl]
  congr 2
  exact Subtype.ext ((right_name i x).trans (left_name (i-1) hx).symm)

theorem linked_value {T U V : Table d} (h : Links T U V) (i : Fin 3) (g : K) :
    tableAt T U V (key i g).1 (key i g).2 = tableAt T U V i g := by
  unfold key
  dsimp only
  split
  · next e =>
      let x : Root Order := Multiplicative.ofAdd g.y
      change tableAt T U V (i-1) (left Order x) = tableAt T U V i g
      exact (show tableAt T U V (i-1) (left Order x) = tableAt T U V i (right Order x) by
        fin_cases i
        · exact h.2.2 x
        · exact h.1 x
        · exact h.2.1 x).trans (congrArg (tableAt T U V i) e.symm)
  · rfl

theorem one_entry (X : BoundaryDomains.Table (Register b n) d) (i : Fin 3) :
    entry X i 1 = 1 := by
  rw [entry,item,dite_eq_left rfl,atom_one]

end BoundaryDomains.RootTable
