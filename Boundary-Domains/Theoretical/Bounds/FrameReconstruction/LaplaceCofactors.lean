import Statement.Bounds.FrameReconstruction.LaplaceGram

/-! # Agreement with the determinant and adjugate, including empty matrices -/

noncomputable section
namespace BoundaryDomains.Bounds.FrameCode

open Matrix
open scoped Matrix

variable {r : ℕ}

theorem expand_det (A : Block ℤ r r) : expand r A = A.det := by
  induction r with
  | zero => exact det_isEmpty.symm
  | succ r ih =>
    rw [expand,det_succ_row_zero]
    exact Finset.sum_congr rfl fun j _ => congrArg (fun a => (-1)^j.val * A 0 j * a) (ih _)

theorem cofactors_adj (A : Block ℤ r r) : cofactors A = A.adjugate := by
  ext i j
  rw [cofactors,of_apply,expand_det,adjugate_apply]

end BoundaryDomains.Bounds.FrameCode
