import Statement.Foundations.LoopMachine.StackSteps

/-! # Leaving a new register untouched by a computation -/

noncomputable section
namespace BoundaryDomains.Bounded.Stack

open scoped Classical

def nextSlot (r i : ℕ) : ℕ := if i < r then i else i+1

def insertAt (r : ℕ) (u : Bits) (s : Store) : Store :=
  fun j => if j < r then s j else if j = r then u else s (j-1)

def Command.openAt (r : ℕ) : Command → Command
  | .pass => .pass
  | .push i b => .push (nextSlot r i) b
  | .pop i => .pop (nextSlot r i)
  | .read i j => .read (nextSlot r i) (nextSlot r j)
  | .seq a b => .seq (a.openAt r) (b.openAt r)
  | .branch i b a c => .branch (nextSlot r i) b (a.openAt r) (c.openAt r)
  | .loop i a => .loop (nextSlot r i) (a.openAt r)

end BoundaryDomains.Bounded.Stack
