import Theoretical.Inverse.EdgePhases.OffsetTable
import Theoretical.Foundations.GroupWitness.PlaceWords

/-! # The two ends of each shifted word chain -/

noncomputable section
namespace BoundaryDomains.Phase

open Matrix Reader Program RankCost Short Compiler RootTable
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

open Forms LocalRepair

variable {d n a b : ℕ} {T U V : RootTable.Table d} {Z : Square d} {β : ℝ} {w : Text}

theorem shifted_target : target (shifted b n w T U V Z β) = Z := by
  change Z^1 = Z
  exact pow_one Z

theorem shifted_next (k : Fin 3) :
    eval (shifted b n w T U V Z β) (powerTest b n k).term = 0 := by
  rw [read_next,shifted_target]
  change Z^(k.val+1+1) - Z^(k.val+1)*Z = 0
  rw [pow_succ,sub_self]

theorem shifted_five : eval (shifted b n w T U V Z β) (fiveTerms b n) = quartic Z := by
  rw [read_five,shifted_target]
  rfl

theorem shifted_partial (hw : w.length = n+2)
    (hl : ∀ s, (nameRoot b n s).read (shifted b n w T U V Z β) =
      (evaluate (readRoots T U V) s).val)
    (he : Z = rotation β • tailValue T U V w 0) (i : Fin b) {k : ℕ} (hk : k ≤ n+1) :
    (partialName n w i k).read (shifted b n w T U V Z β) =
      bump n β k • tailValue T U V w k := by
  cases k with
  | zero => rw [partial_start,shifted_target,start_bump,he]
  | succ k =>
    by_cases h : k < n
    · rw [partialName,ite_eq_right (by omega),dite_eq_left (by omega)]
      rfl
    have h' : k = n := by omega
    subst k
    rw [partial_end,hl,tail_last _ _ _ hw,end_bump,one_smul]

end BoundaryDomains.Phase
