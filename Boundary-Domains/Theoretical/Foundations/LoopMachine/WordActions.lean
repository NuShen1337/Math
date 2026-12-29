import Theoretical.Foundations.LoopMachine.NextScope

/-! # Constant words, leading bits and tails -/

noncomputable section
namespace BoundaryDomains.Bounded.Stack

open scoped Classical

variable {A : Type} {B : Frame A} {w : A → Bits}

theorem WordProgram.nil (B : Frame A) : WordProgram B (fun _ => []) := by
  refine ⟨Small.const 0,(Can.pass B.mass B.bank).finish ?_⟩
  exact fun x => (put_back (B.clear x B.top le_rfl)).symm

theorem WordProgram.cons (hw : WordProgram B w) (b : Bool) :
    WordProgram B (fun x => b :: w x) := by
  refine ⟨hw.1.add (Small.const 1),hw.2.thenDo ?_⟩
  apply (Can.push B.mass (B.assign w) B.top b).finish
  intro x
  simp only [Frame.assign,put_here,put_twice]

theorem WordProgram.literal (B : Frame A) (v : Bits) : WordProgram B (fun _ => v) := by
  induction v with
  | nil => exact .nil _
  | cons b l ih => exact ih.cons b

theorem WordProgram.tail (hw : WordProgram B w) :
    WordProgram B (fun x => (w x).tail) := by
  refine ⟨hw.1.mono (fun x => by simp),hw.2.thenDo ?_⟩
  apply (Can.pop B.mass (B.assign w) B.top).finish
  intro x
  simp only [Frame.assign,put_here,put_twice]

end BoundaryDomains.Bounded.Stack
