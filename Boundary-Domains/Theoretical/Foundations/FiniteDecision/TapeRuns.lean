import Theoretical.Foundations.FiniteDecision.TapeRead
import Theoretical.Foundations.FiniteTestSteps.RowCodes
import Theoretical.Foundations.Oracle.AtomLogic

/-! # Computing clause tags and variable names from a tape -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem normalized_run {A : Type} [Alphabet A] {v i : A → ℕ}
    (hv : Run Zero v) (hi : Run Zero i) : Run Zero (fun a => normalizeClause (v a) (i a)) := by
  have h := hi.unpair.right
  have hx := h.unpair.left.nmod hv
  have hy := h.unpair.right
  exact (hi.unpair.left.neqNat (.const 0)).ite ((Run.const 0).npair (h.nmod hv))
    ((hi.unpair.left.neqNat (.const 1)).ite
      ((Run.const 1).npair (hx.npair ((hy.unpair.left.nmod hv).npair (hy.unpair.right.nmod hv))))
      ((Run.const 2).npair (hx.npair (hy.nmod hv))))

theorem count_run : Run Zero (fun a => (readTape a).count) := by
  simp only [tape_count]
  exact ((Run.const 0).nlt Run.fst).ite Run.snd.left (.const 0)

theorem position_run : Run Zero (fun x : Tape × ℕ => readNumber (readTape x.1) x.2) := by
  simp only [read_position]
  exact (Run.snd.nlt (count_run.comp Run.fst)).ite
    (normalized_run Run.fst.left (item_run Run.fst.right.right Run.snd)) (.const 0)

end BoundaryDomains.FiniteTest
