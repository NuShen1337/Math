import Statement.Inverse.GraphMinimum.JoinTests

/-! # Evaluating the polynomial pair on a chosen side -/

noncomputable section
namespace BoundaryDomains.Minimum

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W I J K : Type} {d m n k : ℕ} {x y z s t : ℝ}
  {G : V → V → Prop} {H : W → W → Prop}

theorem deficit_eval (T : Table (I × Bool) d) (side : Bool) (i : I) :
    eval T (deficit side i) =
      Residual.half ((if side then reflected T else direct T) i) := by
  cases side <;> simp [deficit,Expr.minus,letter,eval,Residual.half,reflected,direct,sub_eq_add_neg]

theorem multiplier_eval (T : Table (I × Bool) d) (side : Bool) (i : I) :
    eval T (multiplier side i) =
      Residual.corrected ((if side then reflected T else direct T) i) := by
  simp [multiplier,Expr.minus,eval,deficit_eval,Residual.corrected,sub_eq_add_neg]

end BoundaryDomains.Minimum
