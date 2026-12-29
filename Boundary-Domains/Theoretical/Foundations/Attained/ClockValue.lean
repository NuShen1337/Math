import Theoretical.Foundations.Attained.ClockSigns
import Theoretical.Foundations.Attained.CodeOrder
import Theoretical.Foundations.EffectiveGraphs.EdgeRead

/-! # The three ranges of a start word on actual slot numbers -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem binary_digits {a : ℕ} (h : a < 2^width n) :
    binary n a = digits (width n) a := by
  rw [binary,dite_eq_left h]
  exact congrArg ofLex (numbered (width n) ⟨a,h⟩)

theorem start_true (T : Graph) (i : Fin T.n) (s : Slot T.n) :
    start T.G i s = true ↔ recordBit T i (slotCode T.n s) := by
  rcases slot_split s with ⟨j,rfl⟩|⟨j,rfl⟩|⟨j,rfl⟩
  · have ht := clock_space T.n
    have hl : 2*i.val+1 < 2^width T.n := by omega
    rw [tick_number]
    change binary T.n (2*i.val+1) j = true ↔ _
    rw [binary_digits hl]
    simp only [digits,recordBit,j.isLt,true_and,not_le.mpr j.isLt,false_and,
      show j.val ≠ width T.n + (T.n + i.val) by omega,or_false]
  · rw [mark_number]
    change decide (j ≠ i ∧ ¬T.G.Adj i j) = true ↔ _
    simp only [decide_eq_true_eq,recordBit,Nat.add_sub_cancel_left,
      show ¬width T.n + j.val < width T.n by omega,false_and,false_or,
      show width T.n ≤ width T.n + j.val by omega,
      show width T.n + j.val < width T.n + T.n by omega,true_and,
      show width T.n + j.val ≠ width T.n + (T.n + i.val) by omega,or_false,Graph.at_fin]
    exact and_congr (not_congr Fin.ext_iff) Iff.rfl
  · rw [test_number]
    change decide (j = i) = true ↔ _
    simp only [decide_eq_true_eq,recordBit,
      show ¬width T.n + (T.n+j.val) < width T.n by omega,
      show ¬width T.n + (T.n+j.val) < width T.n + T.n by omega,
      false_and,and_false,false_or,add_right_inj,Fin.ext_iff]

end BoundaryDomains.Attained
