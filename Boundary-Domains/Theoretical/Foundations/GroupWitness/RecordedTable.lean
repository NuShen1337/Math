import Statement.Foundations.GroupProgram.AssignmentData
import Theoretical.Foundations.GroupProgram.LetterLaws

/-! # Assigning the original table entries and their inverses -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Forms LocalRepair RankCost Program Short
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d n a b : ℕ} {F : Coeff} {t : ℝ}

variable {T U V : Table d} {Z : Sq d} {w : Text}

theorem table_entry (h : Links T U V) (hT : T 1 = 1) (hU : U 1 = 1) (hV : V 1 = 1)
    (i : Fin 3) (g : K) :
    entry (assignment b n w T U V Z) i g = (tableAt T U V i g).val := by
  by_cases hg : g = 1
  · subst g
    rw [one_entry]
    fin_cases i
    · exact congrArg Units.val hT.symm
    · exact congrArg Units.val hU.symm
    · exact congrArg Units.val hV.symm
  rw [entry,item,dite_eq_right hg]
  exact congrArg Units.val (linked_value h i g)

theorem table_unitary (hu : ∀ g, (T g).val ∈ unitary (Sq d) ∧
    (U g).val ∈ unitary (Sq d) ∧ (V g).val ∈ unitary (Sq d)) (i : Fin 3) (g : K) :
    (tableAt T U V i g).val ∈ unitary (Sq d) := by
  fin_cases i
  · exact (hu g).1
  · exact (hu g).2.1
  · exact (hu g).2.2

theorem unitary_inverse {A : (Sq d)ˣ} (h : A.val ∈ unitary (Sq d)) :
    A.valᴴ = (A⁻¹).val := by
  calc
    _ = A.valᴴ * (A.val * (A⁻¹).val) := by rw [show A.val * (A⁻¹).val = 1 from A.val_inv,mul_one]
    _ = _ := by rw [← mul_assoc,show A.valᴴ * A.val = 1 from h.1,one_mul]

theorem assigned_letter (h : Links T U V) (hT : T 1 = 1) (hU : U 1 = 1) (hV : V 1 = 1)
    (hu : ∀ g, (T g).val ∈ unitary (Sq d) ∧
      (U g).val ∈ unitary (Sq d) ∧ (V g).val ∈ unitary (Sq d)) (s : Symbol Order) :
    (nameRoot b n s).read (assignment b n w T U V Z) =
      (evaluate (readRoots T U V) s).val := by
  apply phase_label (table_entry h hT hU hV)
  intro i g
  rw [table_entry h hT hU hV]
  exact unitary_inverse (table_unitary hu _ _)

end BoundaryDomains.RootTable
