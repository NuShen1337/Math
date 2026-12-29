import Statement.Bounds.OrientedCut.IncomingData

/-! # Both orientations of a star with two leaves -/

noncomputable section
namespace BoundaryDomains.Bounds.Oriented

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical
variable {H : Square 1} {D : Table (Fin 3) 1} {z : ℝ}

def outward (i : Fin 3) : Finset (Fin 3) := if i = 0 then ∅ else {0}

def inward (i : Fin 3) : Finset (Fin 3) := if i = 0 then {1,2} else ∅

end BoundaryDomains.Bounds.Oriented
