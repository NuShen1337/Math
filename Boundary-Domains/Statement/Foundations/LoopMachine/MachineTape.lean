import Statement.Foundations.LoopMachine.LoopState

/-! # A tape whose bits and unary slots a stack program can read -/

noncomputable section
namespace BoundaryDomains.Bounded.Stack

open scoped Classical

variable {A : Type}

structure Available (B : Frame A) (s : A → Tape) : Prop where
  word : WordProgram B (fun x => (s x).word)
  slots : ∀ i, NumberProgram B (fun x => (s x).atSlot i)
  mass : Small B.mass (fun x => (s x).mass)

def input (w : A → Bits) : Frame A where
  mass x := (w x).length
  top := 1
  bank x := put blank 0 (w x)
  clear := by
    intro x i hi
    simp [put,blank,show i ≠ 0 from by omega]

end BoundaryDomains.Bounded.Stack
