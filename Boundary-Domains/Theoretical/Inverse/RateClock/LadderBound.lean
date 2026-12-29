import Theoretical.Inverse.RateClock.LadderEval

/-! # Residual bounds from the finite gate list -/

noncomputable section
namespace BoundaryDomains.Rates

open Matrix Finset Program Filter Topology Clock Ordered Real
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n m h p k N : ℕ} {F : Coeff} {x y z t b c ε : ℝ} {r : ℚ}
  {A B : Square d} {V J W : Type}

theorem row_feasible {X : Table (Wire h) d} (hx : Feasible F X) (i : Fin (h+1)) :
    Feasible F (row X i) :=
  fun _ => hx _

theorem read_pos {X : Table (Wire h) d} (hx : Feasible F X) (i : Fin (h+1)) :
    0 ≤ read X i ∧ read X i ≤ 1 :=
  positive_defect (hx (i,0)).1

theorem stage_bound {X : Table (Wire h) d} (he : ∀ j, ‖eval X (ladder h k r j)‖ ≤ t)
    (i : Fin h) : ‖residual X i‖ ≤ 2*t := by
  rw [← stage_eval]
  exact quad_norm (he (.inr (i,false,false))) (he (.inr (i,false,true)))
    (he (.inr (i,true,false))) (he (.inr (i,true,true)))

end BoundaryDomains.Rates
