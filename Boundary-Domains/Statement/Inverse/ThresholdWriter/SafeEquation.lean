import Statement.Inverse.Shortening.ShortData

/-! # Reserving coefficient mass for a same-window realization -/

noncomputable section
namespace BoundaryDomains.Minimum

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W I J K : Type} {d m n k : ℕ} {x y z s t : ℝ}
  {G : V → V → Prop} {H : W → W → Prop}

/-- The two constant terms cancel. Their absolute multiplicities keep the
output of the averaging circuit within its original tolerance. -/
def reserve (f : Expr V) : Expr V := .add (.const 2) (.add (.const (-2)) f)

def reserved (L : J → Expr V) (j : J) := reserve (L j)

end BoundaryDomains.Minimum
