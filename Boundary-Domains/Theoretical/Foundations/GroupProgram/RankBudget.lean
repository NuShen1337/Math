import Theoretical.Foundations.GroupProgram.TestCharge
import Theoretical.Foundations.GroupProgram.RecordedPowers
import Theoretical.Foundations.GroupProgram.SuffixRanks

/-! # Every feasible tuple pays for the full list with the given multiplicities -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Forms LocalRepair RankCost Program Short
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d n a b : ℕ} {F : Coeff} {t : ℝ}

variable {X : BoundaryDomains.Table (Register b n) d} {w : Text}

theorem recovery_loss (a : ℕ) (hw : w.length = n+2) (hx : Feasible F X) :
    expense a b (readTable hx 0) (readTable hx 1) (readTable hx 2) w (target X)
      ≤ numerator (tests a b n w) 0 X := by
  have hm (i : Fin 3) (g : K) : entry X i g =
      (tableAt (readTable hx 0) (readTable hx 1) (readTable hx 2) i g).val := by
    rw [at_read,read_entry]
  rw [count_occurrences,totalBill,multiplication_bill hm,expense]
  refine Nat.add_le_add (Nat.add_le_add le_rfl ?_) (recover_power X)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => recover_word hw hx i)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using hs

theorem weight_cost (T U V : Table d) (Z : Sq d) :
    expense (2*wordConstant 720) 2 T U V (mainWord Order) Z = unitLoss T U V Z := by
  rw [expense,wordError,tail_zero,unitLoss]

theorem first_cost (T U V : Table d) (Z : Sq d) :
    expense 1 1 T U V (mainWord Order) Z = firstLoss T U V Z := by
  rw [expense,wordError,tail_zero,firstLoss,one_mul,one_mul]

end BoundaryDomains.RootTable
