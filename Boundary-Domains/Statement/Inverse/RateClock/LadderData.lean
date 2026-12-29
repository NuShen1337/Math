import Statement.Inverse.Neutral.NeutralData
import Statement.Inverse.Neutral.Switchboard

/-! # Binary levels on one common physical space -/

noncomputable section
namespace BoundaryDomains.Rates

open Matrix Finset Program Filter Topology Clock Ordered Real
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n m h p k N : ℕ} {F : Coeff} {x y z t b c ε : ℝ} {r : ℚ}
  {A B : Square d} {V J W : Type}

abbrev Wire (h : ℕ) := Fin (h+1) × Controls

abbrev Tests (h : ℕ) := Unit ⊕ (Fin h × Sides)

def row (X : Table (Wire h) d) (i : Fin (h+1)) : Input d := fun j => X (i,j)

def read (X : Table (Wire h) d) (i : Fin (h+1)) := defect (X (i,0))

def radix (h : ℕ) := 2^h

def residual (X : Table (Wire h) d) (i : Fin h) : Square (d+d) :=
  let Y := read X i.castSucc
  let W := rotation (row X i.castSucc)
  W * diagonalPair (Y,Y) * star W - diagonalPair (1,read X i.succ)

end BoundaryDomains.Rates
