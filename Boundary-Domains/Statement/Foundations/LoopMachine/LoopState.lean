import Statement.Foundations.LoopMachine.StackContext

/-! # Register layout of a counted loop -/

noncomputable section
namespace BoundaryDomains.Bounded.Stack

open scoped Classical

variable {A D : Type}

/-- The three active stacks hold the result so far, the countdown and
the index of the next step. The new result goes to the following stack. -/
def active (B : Frame A) (w : A → Bits) (r j : A → ℕ) : Frame A :=
  ((B.extend w).extend (fun x => unary (r x))).extend (fun x => unary (j x))

def loopState (B : Frame A) (n : A → ℕ) (v : A → ℕ → Bits) (x : A) (j : ℕ) : Store :=
  put (put (put (B.bank x) B.top (v x j)) (B.top+1) (unary (n x-j))) (B.top+2) (unary j)

structure Access (B : Frame A) (P : Frame D) (π : D → A) : Prop where
  sameMass : ∀ y, B.mass (π y) = P.mass y
  words : ∀ w : A → Bits, WordProgram B w → WordProgram P (fun y => w (π y))

end BoundaryDomains.Bounded.Stack
