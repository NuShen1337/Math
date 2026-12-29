import Paper.Foundations.Resources.Budget
import Theoretical.Foundations.Tables.Edge

/-! # The edge can survive at the first excluded denominator threshold -/

noncomputable section
namespace BoundaryDomains.OrderAudit

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d : ℕ} {V : Type*} {P Q : Square d}

theorem boundary_identity (hd : 0 < d) :
    let A : Table Bool d := fun _ => 1
    Fits .rational (fun i j => i ≠ j) 1 A ∧ Clears 1 A ∧
    A false * A true ≠ 0 ∧ score A = 2 := by
  intro A
  have : NeZero d := ⟨hd.ne'⟩
  refine ⟨⟨fun _ => projection_one _,fun _ => admits_one_matrix _,fun _ _ _ => ?_⟩,
    ⟨one_pos,?_⟩,?_,?_⟩
  · simpa only [A,mul_one] using (projection_one d).norm_le_one
  · intro _ i j
    refine ⟨if i = j then 1 else 0,?_⟩
    simp [A,Matrix.one_apply]
  · simp [A]
  simp [score,totalRank,A,← two_mul,
    show (d:ℝ) ≠ 0 by positivity]

end BoundaryDomains.OrderAudit
