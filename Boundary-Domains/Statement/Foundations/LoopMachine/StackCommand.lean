import Statement.Foundations.FiniteTestLoops.LoopWord

/-! # Commands on stacks of bits -/

noncomputable section
namespace BoundaryDomains.Bounded.Stack

open scoped Classical

abbrev Bits := List Bool

abbrev Store := ℕ → Bits

def blank : Store := fun _ => []

def put (s : Store) (i : ℕ) (w : Bits) : Store := fun j => if j = i then w else s j

/-- Registers are named by naturals. The translator reserves only the
finitely many stack indices mentioned by the command. -/
inductive Command where
  | pass
  | push (i : ℕ) (b : Bool)
  | pop (i : ℕ)
  | read (i j : ℕ)
  | seq (p q : Command)
  | branch (i : ℕ) (b : Option Bool) (p q : Command)
  | loop (i : ℕ) (p : Command)

end BoundaryDomains.Bounded.Stack
