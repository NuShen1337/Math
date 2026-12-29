import Statement.Inverse.Obstruction.GateOps

/-! # Evaluation of subtraction and midpoints -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem difference_eval (T : Table I d) (f g : Expr I) :
    eval T (difference f g) = eval T f - eval T g := by
  simp [difference,eval,sub_eq_add_neg]

theorem midpoint_eval (T : Table I d) (f g : Expr I) :
    eval T (midpoint f g) = Short.half (eval T f) (eval T g) := by
  simp [midpoint,eval,Short.half]

end BoundaryDomains.RankRing
