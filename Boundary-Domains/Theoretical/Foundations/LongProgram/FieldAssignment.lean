import Theoretical.Foundations.Coefficients.EntryAlgebra
import Theoretical.Foundations.GroupWitness.ExactCharges

/-! # All word suffixes and auxiliary powers stay in the original coefficient field -/

noncomputable section
namespace BoundaryDomains.RootTable

open Forms LocalRepair RankCost Matrix Program Short Filter Topology
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d n a b : ℕ} {F : Coeff} {t : ℝ}

variable {X : BoundaryDomains.Table (Register b n) d}

theorem read_field (hx : Feasible F X) (i : Fin 3) (g : K) :
    (readTable hx i g).val ∈ unitary (Sq d) ∧ Entries F (readTable hx i g).val := by
  by_cases he : g = 1
  · rw [he,read_identity,Units.val_one]
    exact ⟨(unitary _).one_mem,Entries.one F⟩
  rw [readTable,dite_eq_right he]
  exact hx (.inl ⟨key i g,i,g,he,rfl⟩)

theorem original_unitaries (hx : Feasible F X) (g : K) :
    (readTable hx 0 g).val ∈ unitary (Sq d) ∧
    (readTable hx 1 g).val ∈ unitary (Sq d) ∧ (readTable hx 2 g).val ∈ unitary (Sq d) := by
  exact ⟨(read_field hx 0 g).1,(read_field hx 1 g).1,(read_field hx 2 g).1⟩

theorem signed_field (hx : Feasible F X) (s : Symbol Order) :
    Entries F (evaluate (readRoots (readTable hx 0) (readTable hx 1) (readTable hx 2)) s).val := by
  have h (i : Fin 3) (g : K) : Entries F ((readTable hx i g)⁻¹).val := by
    rw [← unitary_inverse (read_field hx i g).1]
    exact (read_field hx i g).2.star
  simp only [evaluate,readRoots]
  split_ifs <;> first | apply h | exact (read_field hx _ _).2

theorem suffix_field (hx : Feasible F X) (w : Text) (k : ℕ) :
    Entries F (tailValue (readTable hx 0) (readTable hx 1) (readTable hx 2) w k) := by
  unfold tailValue
  induction w.drop k with
  | nil => exact Entries.one F
  | cons s w ih => exact (signed_field hx s).mul ih

theorem restored_assignment (hx : Feasible F X) (w : Text) :
    Feasible F (assignment b n w (readTable hx 0) (readTable hx 1) (readTable hx 2) (target X)) := by
  have ht : Entries F (target X) := (hx _).2
  have hu : target X ∈ unitary (Sq d) := (hx _).1
  intro i
  refine ⟨(assignment_feasible b n w (original_unitaries hx) hu i).1,?_⟩
  rcases i with l | i | ⟨j,k⟩
  · rw [assignment,at_read]
    exact (read_field hx _ _).2
  · have hh (r : ℕ) : Entries F (target X ^ r) := by
      induction r with
      | zero => rw [pow_zero];exact Entries.one F
      | succ r ih => rw [pow_succ];exact ih.mul ht
    exact hh (i.val+1)
  · exact suffix_field hx w (k.val+1)

end BoundaryDomains.RootTable
