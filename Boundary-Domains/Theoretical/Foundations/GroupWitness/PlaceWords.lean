import Theoretical.Foundations.GroupWitness.RecordedTable
import Theoretical.Foundations.GroupWitness.PlacePowers
import Theoretical.Foundations.GroupProgram.SuffixRanks

/-! # Private word records put the entire loss at the final comparison -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Forms LocalRepair RankCost Program Short
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d n a b : ℕ} {F : Coeff} {t : ℝ}

variable {T U V : Table d} {Z : Sq d} {w : Text} {i : Fin b}

theorem assigned_partial (hw : w.length = n+2)
    (hl : ∀ s, (nameRoot b n s).read (assignment b n w T U V Z) =
      (evaluate (readRoots T U V) s).val)
    (i : Fin b) {k : ℕ} (hk : k < n+1) :
    (partialName n w i (k+1)).read (assignment b n w T U V Z) =
      tailValue T U V w (k+1) := by
  by_cases h : k < n
  · rw [partialName,ite_eq_right (by omega),dite_eq_left (by omega)]
    rfl
  have he : k = n := by omega
  subst k
  rw [partial_end,hl,tail_last _ _ _ hw]

theorem assigned_step (hw : w.length = n+2)
    (hl : ∀ s, (nameRoot b n s).read (assignment b n w T U V Z) =
      (evaluate (readRoots T U V) s).val) (i : Fin b) (k : Fin (n+1)) :
    eval (assignment b n w T U V Z) (wordTest n w i k).term =
      (partialName n w i k.val).read (assignment b n w T U V Z) -
        tailValue T U V w k.val := by
  rw [wordTest,record_value,hl,assigned_partial hw hl _ k.isLt,
    ← tail_step _ _ _ (show k.val < w.length by omega)]

theorem assigned_word (hw : w.length = n+2)
    (hl : ∀ s, (nameRoot b n s).read (assignment b n w T U V Z) =
      (evaluate (readRoots T U V) s).val) (i : Fin b) :
    wordBill w (assignment b n w T U V Z) i = wordError T U V w Z := by
  rw [wordBill,Fin.sum_univ_succ,assigned_step hw hl,Fin.val_zero,partial_start,
    assigned_target,wordError]
  have hz (k : Fin n) :
      eval (assignment b n w T U V Z) (wordTest n w i k.succ).term = 0 := by
    rw [assigned_step hw hl,Fin.val_succ,assigned_partial hw hl _ (by omega),sub_self]
  simp only [hz,rank_zero,Finset.sum_const_zero,add_zero]

end BoundaryDomains.RootTable
