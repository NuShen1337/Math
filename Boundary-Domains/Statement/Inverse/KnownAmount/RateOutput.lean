import Statement.Inverse.EffectiveProgram.ApplyCompiler
import Statement.Inverse.RateLaw.ShapeData

/-! # Order and quota algorithm for the power and logarithmic laws -/

namespace BoundaryDomains.CodeGraph

def rateProgram (u : Bool) (s : ℚ) : Input :=
  fromExpr (Rates.list u s.num.toNat s.den)

def rateGraph (u : Bool) (s : ℚ) (g : ℕ) := (rateProgram u s).cubic g

end BoundaryDomains.CodeGraph
