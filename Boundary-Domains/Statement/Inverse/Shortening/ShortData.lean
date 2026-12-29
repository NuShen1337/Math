import Statement.Inverse.Shortening.EquationData

/-! # A nonempty list of relations and its uniform threshold factor -/

noncomputable section
namespace BoundaryDomains.Short

open Matrix Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W U I J : Type} {d : ℕ} {F : Coeff} {t s : ℝ} {X : Table V d}

def equations (L : J → Expr V) (j : J) := oneEquation (L j)

variable [Fintype J] (L : J → Expr V)

abbrev Wires := V ⊕ Bundle (equations L)

def rows [IndexOrder J] : List (Gate (Wires L)) :=
  if Fintype.card J = 0 then [.root blank] else aggregate (equations L)

def shorten [IndexOrder J] := gateList (rows L)

def factor : ℝ := 1 + ∑ j, allowance (L j)

end BoundaryDomains.Short
