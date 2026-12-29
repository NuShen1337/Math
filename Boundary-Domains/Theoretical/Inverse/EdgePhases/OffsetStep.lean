import Theoretical.Inverse.EdgePhases.OffsetNames
import Theoretical.Inverse.EdgePhases.ProjectionOverlap

/-! # Distributing the phase error equally over all multiplication tests -/

noncomputable section
namespace BoundaryDomains.Phase

open Matrix Reader Program RankCost Short Compiler RootTable
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

open Forms LocalRepair

variable {d n a b : ℕ} {T U V : RootTable.Table d} {Z : Square d} {β : ℝ} {w : Text}

theorem shifted_step (hw : w.length = n+2)
    (hl : ∀ s, (nameRoot b n s).read (shifted b n w T U V Z β) =
      (evaluate (readRoots T U V) s).val)
    (he : Z = rotation β • tailValue T U V w 0) (i : Fin b) (k : Fin (n+1)) :
    eval (shifted b n w T U V Z β) (wordTest n w i k).term =
      (bump n β k.val - bump n β (k.val+1)) • tailValue T U V w k.val := by
  rw [wordTest,record_value,hl,shifted_partial hw hl he i k.isLt.le,
    shifted_partial hw hl he i k.isLt,mul_smul_comm,
    ← tail_step _ _ _ (show k.val < w.length by omega),sub_smul]

theorem shifted_word_bound (hw : w.length = n+2)
    (hl : ∀ s, (nameRoot b n s).read (shifted b n w T U V Z β) =
      (evaluate (readRoots T U V) s).val)
    (hu : ∀ g, (T g).val ∈ unitary (Square d) ∧
      (U g).val ∈ unitary (Square d) ∧ (V g).val ∈ unitary (Square d))
    (he : Z = rotation β • tailValue T U V w 0) (i : Fin b) (k : Fin (n+1)) :
    ‖eval (shifted b n w T U V Z β) (wordTest n w i k).term‖ ≤ |β| / (n+1 : ℝ) := by
  rw [shifted_step hw hl he,norm_smul]
  have hc := frame_contraction (A := tailValue T U V w k.val) (tail_unitary hu w k.val).1
  exact (mul_le_of_le_one_right (norm_nonneg _) hc).trans (bump_increment k.isLt)

end BoundaryDomains.Phase
