import Theoretical.Foundations.LoopMachine.TapeCode

/-! # Printing the bits from last to first leaves the output in order -/

noncomputable section
namespace BoundaryDomains.Bounded.Stack

open scoped Classical

variable {A : Type} {B : Frame A} {w : A → Bits} {n : A → ℕ}

theorem prepend_test (hn : NumberProgram B n) (hw : WordProgram B w) :
    WordProgram B (fun x => decide (n x ≠ 0) :: w x) := by
  apply (WordProgram.branch hn none (hw.cons false) (hw.cons true)).ext
  intro x
  simp only [List.head?_eq_none_iff,unary_empty]
  by_cases h : n x = 0 <;> simp [h]

theorem print_words (P : Printer) (hs : Available B (fun x => initial (w x))) :
    WordProgram B (fun x => P.run (w x)) := by
  let n := fun x => P.width.eval (initial (w x))
  let v := fun x i => (P.run (w x)).drop (n x - i)
  have hn : NumberProgram B n := evaluate P.width hs
  have he (x : A) : (P.run (w x)).length = n x := by
    simp [Printer.run,n]
  have hv : WordProgram B (fun x => v x 0) := by
    apply (WordProgram.nil B).ext
    intro x
    simp [v,← he]
  have hl (x : A) (i : ℕ) (_hi : i ≤ n x) : (v x i).length ≤ n x := by
    simp [v,he]
  apply (WordProgram.counted hn v hv hn.small hl ?_).ext
  · intro x
    simp [v]
  intro D R π j hj hπ hi hc
  have hpos := (hπ.number hn).sub hi.succ
  have hm := evaluate P.mark ((hs.view hπ).push hpos)
  apply (prepend_test hm hc).ext
  intro y
  have ht : n (π y) - (j y + 1) < (P.run (w (π y))).length := by
    rw [he]
    have := hj y
    omega
  have hsub : n (π y) - (j y + 1) + 1 = n (π y) - j y := by
    have := hj y
    omega
  dsimp only [v]
  rw [List.drop_eq_getElem_cons ht,hsub]
  simp only [Printer.run,List.getElem_ofFn]

end BoundaryDomains.Bounded.Stack
