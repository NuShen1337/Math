import Statement.Foundations.HomInput.RawTargets
import Theoretical.Foundations.HomInput.RemoveOrientation
import Theoretical.Foundations.HomInput.RelabelTarget
import Theoretical.Foundations.Attained.GameCopies

/-! # Exact target identifications for the two cited problems -/

noncomputable section
namespace BoundaryDomains.HomInput

open Effective Flips Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {V W U : Type} {d n k : ℕ} {Y : Graph}

open Attained

theorem named_odd (k : ℕ) : oddInput k ↔ maps oddThree (decode oddThree.n k) := by
  refine Iff.trans ?_ (assignment_iff oddThree k)
  exact target_names (Fintype.equivFin PairsOfFive).symm (fun _ _ => Iff.rfl)

theorem named_cycle (k : ℕ) : cycleInput k ↔ maps fiveCycle (decode fiveCycle.n k) := by
  refine Iff.trans ?_ (assignment_iff fiveCycle k)
  apply target_names (Equiv.refl (Fin 5))
  intro i j
  change i+1 = j ∨ j+1 = i ↔ i-j = 1 ∨ j-i = 1
  rw [sub_eq_iff_eq_add',sub_eq_iff_eq_add']
  tauto

end BoundaryDomains.HomInput
