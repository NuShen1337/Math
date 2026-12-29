import Statement.Inverse.CounterCode.CircuitData

/-! # Paths with clock and output labels -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {Q : Type}

inductive Journey (f : Net Q) : Q → File → Q → File → List Mark → Prop
  | nil (x s) : Journey f x s x s []
  | cons {x y s t l i} : f x=some i → Journey f (i.dest s) (i.act s) y t l →
      Journey f x s y t (i.label :: l)

def Walk (f : Net Q) (x : Q) (s : File) (y : Q) (t : File) (n : ℕ) (w : List Action) : Prop :=
  ∃ l : List Action, Journey f x s y t (l.map plain) ∧ l.length=n ∧ l.flatMap letters=w

def Through (b : Block) (s t : File) (n : ℕ) (w : List Action) : Prop :=
  Walk b.net (some b.entry) s none t n w

end BoundaryDomains.Counter
