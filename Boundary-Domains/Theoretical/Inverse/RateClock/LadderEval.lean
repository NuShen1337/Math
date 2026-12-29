import Statement.Inverse.RateClock.LadderTerms
import Theoretical.Inverse.Neutral.ClockLower
import Theoretical.Inverse.Shared.SharedEval

/-! # Evaluation of each block and of the closing equation -/

noncomputable section
namespace BoundaryDomains.Rates

open Matrix Finset Program Filter Topology Clock Ordered Real
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n m h p k N : ℕ} {F : Coeff} {x y z t b c ε : ℝ} {r : ℚ}
  {A B : Square d} {V J W : Type}

theorem read_term (X : Table (Wire h) d) (i : Fin (h+1)) :
    eval X (valueExpr i) = read X i := by
  rw [valueExpr,eval_defect]
  rfl

theorem entry_eval (X : Table (Wire h) d) (i : Fin (h+1)) (a b : Bool) :
    eval X (entry i a b) = eval (row X i) (entryTerm a b) := by
  rw [entry,eval_rename]
  rfl

theorem close_eval (X : Table (Wire h) d) (k : ℕ) (r : ℚ) :
    eval X (ladder h k r (.inl ())) =
      read X (Fin.last h) - (r:ℂ) • (read X 0)^k := by
  rw [ladder,eval_difference,read_term,eval,eval_power,read_term,eval,Matrix.smul_mul,Matrix.one_mul]

theorem stage_eval (X : Table (Wire h) d) (i : Fin h) :
    quad (eval X (test i (false,false))) (eval X (test i (false,true)))
      (eval X (test i (true,false))) (eval X (test i (true,true))) = residual X i := by
  rw [residual,rotate_quad,quad_pair,quad_pair,quad_product,quad_star,quad_product,quad_sub]
  simp [test,eval_difference,part,eval,read_term,entry_eval]

end BoundaryDomains.Rates
