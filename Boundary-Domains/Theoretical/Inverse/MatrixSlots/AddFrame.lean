import Theoretical.Inverse.MatrixSlots.AugmentRank
import Statement.Inverse.Programs.ProgramData

/-! # Trace paid for adjoining the missing dimensions -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem enlargement_cost {P Q : Square d} (hp : IsProjection P) (hq : IsProjection Q)
    (h : Q*P=P) : hsSquare (Q-P) = (Q.rank:ℝ)/d - (P.rank:ℝ)/d := by
  have hr := hq.diff hp h
  rw [hsSquare,hr.hermitian,hr.idem,hr.trace_eq_rank,Complex.natCast_re,← sub_div,← Compiler.remove_rank hq hp h,Nat.cast_add,
    add_sub_cancel_right]

end BoundaryDomains.RankRing
