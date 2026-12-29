import Statement.Inverse.Obstruction.GateList

/-! # Rational operations in the free star algebra -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

def difference (f g : Expr I) : Expr I :=
  .add f (.mul (.const (-1)) g)

def midpoint (f g : Expr I) : Expr I :=
  .mul (.const (1/2)) (.add f g)

def addList (f : J → Expr I) (s : List J) : Expr I :=
  s.foldr (fun j e => .add (f j) e) (.const 0)

def addFamily [Fintype J] (f : J → Expr I) : Expr I :=
  addList f univ.toList

end BoundaryDomains.RankRing
