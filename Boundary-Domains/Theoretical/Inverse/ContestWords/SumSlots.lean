import Theoretical.Inverse.ContestWords.SumReject
import Theoretical.Inverse.ContestWords.EarlierCount

/-! # Numerical formulas for the number and position of check slots -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ}
  {w w' : List Action}

open Payment Effective
variable {C : Contest} {L : ℕ → Contest}

theorem count_slots (C : Contest) :
    crossesBefore C (C.labels*C.labels)=C.game.cross.card := by
  rw [sum_reject]
  have h (a : C.game.cross) : a.val.2.val+C.labels*a.val.1.val < C.labels*C.labels :=
    (finProdFinEquiv a.val).isLt
  simp [h]

theorem slot_check (C : Contest) (a : C.game.cross) :
    slot C a.val.1.val a.val.2.val=(C.game.check a).val := by
  rw [slot,sum_reject]
  apply congrArg (C.labels+·)
  let : LinearOrder (Fin C.labels × Fin C.labels) :=
    LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective
  exact order_count C.game.cross a

end BoundaryDomains.Counter
