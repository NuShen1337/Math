import Statement.Bounds.TriangularGrid.EntryDigits

/-! # A finite table search with an exact integer verifier -/

namespace BoundaryDomains.Bounds.TriangleGrid

open Matrix FiniteTest Finset
open scoped Matrix Matrix.Norms.L2Operator

variable {V : Type} {d b p q D B : ℕ}


variable [Fintype V] [DecidableEq V] (E : V → V → Prop) [DecidableRel E]

def accept (p q : ℕ) (c : Digits V d b) : Bool :=
  @decide (verified true E b p q 0 (matrices c)) (by
    unfold verified IntegralSigns integerTest
    infer_instance)

def reward (p q : ℕ) (r : Trial V D B) : ℚ :=
  if accept E p q r.2.2 then amount r.2.2 else 0

def samples (p q D B : ℕ) : Finset ℚ :=
  insert 0 ((univ : Finset (Trial V D B)).image (reward E p q))

def search (p q D B : ℕ) : ℚ :=
  (samples E p q D B).max' (insert_nonempty _ _)

end BoundaryDomains.Bounds.TriangleGrid
