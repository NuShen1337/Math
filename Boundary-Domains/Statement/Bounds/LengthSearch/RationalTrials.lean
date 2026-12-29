import Statement.Bounds.GramTree.GramTreeData
import Mathlib.Computability.Partrec

/-! # Executable enumeration and exact rational acceptance tests -/

namespace BoundaryDomains.Bounds.Bag

open Matrix

variable {d n : ℕ} {M : Block ℚ d d} {a : ℚ}

def lengthTrial (d n : ℕ) : Fin d → ℚ :=
  (Encodable.decode (α := Fin d → ℚ) n).getD 0

def formValue (M : Block ℚ d d) (x : Fin d → ℚ) : ℚ := x ⬝ᵥ M *ᵥ x

def findsLength (M : Block ℚ d d) (a : ℚ) (n : ℕ) : Bool :=
  decide (formValue M (lengthTrial d n) = a)

def findCoordinates (M : Block ℚ d d) (a : ℚ) (h : ∃ n, findsLength M a n = true) :
    Fin d → ℚ := lengthTrial d (Nat.find h)

end BoundaryDomains.Bounds.Bag
