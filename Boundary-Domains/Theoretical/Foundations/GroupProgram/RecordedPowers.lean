import Statement.Foundations.GroupProgram.AssignmentData
import Theoretical.Foundations.RankObstruction.RankCost
import Theoretical.Foundations.GroupProgram.KeyLaws

/-! # All three discrepancies in the powers of Z are charged just once -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Forms LocalRepair RankCost Program Short
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d n a b : ℕ} {F : Coeff} {t : ℝ}

variable (X : BoundaryDomains.Table (Register b n) d)

theorem read_power (i : Fin 4) : (power b n i).read X = X (.inr (.inl i)) := by
  rfl

theorem read_five :
    eval X (fiveTerms b n) =
      X (.inr (.inl 3)) - X (.inr (.inl 2)) - X (.inr (.inl 1)) - target X + 1 := by
  unfold fiveTerms
  simp only [eval,← Atom.read.eq_def,atom_neg,atom_one,read_power,target]
  abel

theorem read_next (k : Fin 3) :
    eval X (powerTest b n k).term = X (.inr (.inl k.succ)) -
      X (.inr (.inl k.castSucc)) * target X := by
  rw [powerTest,record_value,read_power,read_power,read_power]
  rfl

theorem recover_power : (quartic (target X)).rank ≤ powerBill X := by
  rw [powerBill,Fin.sum_univ_three,read_five,read_next,read_next,read_next]
  have h := power_shortening (target X) (X (.inr (.inl 1))) (X (.inr (.inl 2))) (X (.inr (.inl 3)))
  refine h.trans_eq ?_
  change _ = (X (.inr (.inl 1)) - target X * target X).rank +
    (X (.inr (.inl 2)) - X (.inr (.inl 1)) * target X).rank +
    (X (.inr (.inl 3)) - X (.inr (.inl 2)) * target X).rank + _
  ac_rfl

end BoundaryDomains.RootTable
