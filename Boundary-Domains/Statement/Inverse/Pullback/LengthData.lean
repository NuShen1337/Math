import Statement.Inverse.Transfer.ExpressionData
import Statement.Inverse.Pullback.TimeData

/-! # An integer cost computed on the expression tree -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B C H X Y Z P Q : R}
  {a b c s x y z r : ℝ} {i j t n m : ℕ}

def expense : Expr V → ℕ
  | .var _ | .const _ => 1
  | .adj e => expense e
  | .add e f => expense e + expense f
  | .mul e f => expense e + expense f + 16*(expense f+1)

abbrev value [Algebra ℂ R] (X : V → R) : Expr V → R :=
  RankRing.ringValue (algebraMap ℂ R) X

end BoundaryDomains.Controller
