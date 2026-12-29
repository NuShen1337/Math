import Theoretical.Foundations.GroupProgram.RecordedPowers

/-! # The exact power assignment leaves just the quartic test -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Forms LocalRepair RankCost Program Short
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d n a b : ℕ} {F : Coeff} {t : ℝ}

variable {T U V : Table d} {Z : Sq d} {w : Text}

theorem assigned_target : target (assignment b n w T U V Z) = Z := by
  change Z^1 = Z
  exact pow_one Z

theorem assigned_next (k : Fin 3) :
    eval (assignment b n w T U V Z) (powerTest b n k).term = 0 := by
  rw [read_next,assigned_target]
  change Z^(k.val+1+1) - Z^(k.val+1)*Z = 0
  rw [pow_succ,sub_self]

theorem assigned_five :
    eval (assignment b n w T U V Z) (fiveTerms b n) = quartic Z := by
  rw [read_five,assigned_target]
  rfl

theorem assigned_power_bill :
    powerBill (assignment b n w T U V Z) = (quartic Z).rank := by
  simp only [powerBill,assigned_five,assigned_next,rank_zero,Finset.sum_const_zero,zero_add]

end BoundaryDomains.RootTable
