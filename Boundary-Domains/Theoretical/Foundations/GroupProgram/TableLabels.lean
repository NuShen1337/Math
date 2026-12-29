import Statement.Foundations.GroupProgram.AssignmentData
import Theoretical.Foundations.GroupProgram.LetterLaws

/-! # Recovering three linked tables from any feasible tuple -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Forms LocalRepair RankCost Program Short
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d n a b : ℕ} {F : Coeff} {t : ℝ}

variable {X : BoundaryDomains.Table (Register b n) d} {T U V : Table d}

theorem read_entry (hx : Feasible F X) (i : Fin 3) (g : K) :
    (readTable hx i g).val = entry X i g := by
  by_cases he : g = 1
  · subst g
    rw [readTable,dite_eq_left rfl,one_entry]
    rfl
  rw [readTable,dite_eq_right he,entry,item,dite_eq_right he]
  rfl

theorem read_inverse (hx : Feasible F X) (i : Fin 3) (g : K) :
    ((readTable hx i g)⁻¹).val = (entry X i g)ᴴ := by
  by_cases he : g = 1
  · subst g
    rw [readTable,dite_eq_left rfl,one_entry,conjTranspose_one,inv_one]
    rfl
  rw [readTable,dite_eq_right he,entry,item,dite_eq_right he]
  rfl

theorem read_identity (hx : Feasible F X) (i : Fin 3) : readTable hx i 1 = 1 := by
  rw [readTable,dite_eq_left rfl]

theorem read_shared (hx : Feasible F X) (i : Fin 3) (x : Root Order) :
    readTable hx (i-1) (left Order x) = readTable hx i (right Order x) := by
  apply Units.ext
  rw [read_entry,read_entry,entry,entry,shared_name]

theorem read_links (hx : Feasible F X) :
    Links (readTable hx 0) (readTable hx 1) (readTable hx 2) := by
  exact ⟨read_shared hx 1,read_shared hx 2,read_shared hx 0⟩

theorem at_read (hx : Feasible F X) (i : Fin 3) :
    tableAt (readTable hx 0) (readTable hx 1) (readTable hx 2) i = readTable hx i := by
  fin_cases i <;> rfl

theorem read_letter (hx : Feasible F X) (s : Symbol Order) :
    (nameRoot b n s).read X =
      (evaluate (readRoots (readTable hx 0) (readTable hx 1) (readTable hx 2)) s).val := by
  apply phase_label
  · intro i g
    rw [at_read,read_entry]
  · intro i g
    rw [at_read,read_inverse]

end BoundaryDomains.RootTable
