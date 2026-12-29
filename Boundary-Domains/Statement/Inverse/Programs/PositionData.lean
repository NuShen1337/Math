import Statement.Inverse.Programs.DivisionData

/-! # The cyclic assignment in dimension d m -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix
open scoped Matrix

variable {V : Type*} {d m : ℕ}

/-- The i-th standard inclusion. Coordinates use the same reindexing
as the repetition of a table. -/
def slot (d : ℕ) (i : Fin m) : Block ℂ (d*m) d :=
  Matrix.of fun x a => if finProdFinEquiv (a,i) = x then 1 else 0

def slotProjection (d : ℕ) (i : Fin m) : Square (d*m) := slot d i * (slot d i)ᴴ

def cycleStep (d m : ℕ) [NeZero m] : Square (d*m) :=
  ∑ i : Fin m, slot d (i+1) * (slot d i)ᴴ

def markFirst (d m : ℕ) [NeZero m] : Square (d*m) :=
  1 - (slotProjection d (0 : Fin m) + slotProjection d (0 : Fin m))

def cyclicTuple (m : ℕ) [NeZero m] (X : Table V d) : Table (V ⊕ Bool) (d*m)
  | .inl i => amplify m (X i)
  | .inr false => cycleStep d m
  | .inr true => markFirst d m

end BoundaryDomains.Program
