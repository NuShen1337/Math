import Statement.Inverse.NumberedMinimum.MinimumPrinter
import Statement.Inverse.Programs.DivisionData

/-! # A constant threshold by division and an integer shift -/

namespace BoundaryDomains.CodeGraph

open Program SimpleGraph

def ones (n : ℕ) (_ : Fin n) : Expr Unit := .const 1

def constantList (t : ℚ) : Input :=
  fromExpr (divide (ones (t.num.toNat * (t.den-1))) t.den)

def constantGraph (t : ℚ) : Diagram × ℕ :=
  let L := constantList t
  (L.diagram.addPoints t.num.toNat, L.quota)

def Diagram.truncated (A : Diagram) (t : ℚ) : Diagram × ℕ :=
  let T := constantGraph t
  let Z := (A.addPoints T.2).lowerOf T.1
  (Z.1,Z.2+T.2)

end BoundaryDomains.CodeGraph
