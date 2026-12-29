import Theoretical.Foundations.SingleProjection.HalfError
import Theoretical.Foundations.SingleProjection.TraceChange
import Statement.Inverse.Programs.ProgramData

/-! # Single-projection rounding with the normalized constants three and square root three -/

noncomputable section
namespace BoundaryDomains.OrderAudit

open Matrix Forms Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {d : ℕ} {P E T : Square d}

theorem round_in_support [NeZero d] (hp : IsProjection P) (he : IsProjection E) :
    let H := (compression_positive hp he).1.isHermitian
    let T := resolve H.eigenvectorUnitary (fun i => if H.eigenvalues i < 1/2 then 0 else 1)
    let loss := (P*(1-E)).trace.re / d
    IsProjection T ∧ E*T = T ∧ Program.hsSquare (P-T) ≤ 3*loss ∧
      |P.trace.re/d - T.trace.re/d| ≤ Real.sqrt (3*loss) := by
  intro H T loss
  obtain ⟨ht,hs,hb⟩ := supported_rounding hp he
  have hu : trSquare (P-T)/d ≤ 3*loss :=
    (div_le_div_of_nonneg_right hb (Nat.cast_nonneg d : (0:ℝ) ≤ d)).trans_eq
      (mul_div_assoc _ _ _)
  refine ⟨ht,hs,?_,Real.le_sqrt_of_sq_le ((trace_change hp ht (NeZero.pos d)).trans hu)⟩
  rw [Program.hsSquare,conjTranspose_sub,hp.hermitian,ht.hermitian]
  exact hu

end BoundaryDomains.OrderAudit
