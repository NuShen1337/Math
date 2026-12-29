import Theoretical.Inverse.RectangularCuts.CrossCorrection

/-! # The operator-norm correction minimum for arbitrary rectangular shapes -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Forms
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {m n k l : ℕ} {s t : ℝ}

theorem rectangular_minimum (A : Block ℂ m n) (ht : 0 ≤ t) :
    IsLeast {r | ∃ C R : Block ℂ m n, A=C+R ∧ ‖C‖ ≤ t ∧ R.rank=r}
      (rectangularCount A t) := by
  constructor
  · obtain ⟨R,hr,hk⟩ := column_cut A ht
    exact ⟨A-R,R,(sub_add_cancel A R).symm,hr,le_antisymm hk (column_bound hr)⟩
  rintro r ⟨C,R,he,hc,rfl⟩
  apply column_bound (A:=A) (R:=R)
  rwa [he,add_sub_cancel_right]

end BoundaryDomains.Program
