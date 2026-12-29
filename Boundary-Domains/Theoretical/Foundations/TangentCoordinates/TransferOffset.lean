import Theoretical.Foundations.ConcreteForms.NormalCoordinates

/-! # Offset covariance for a single change of orthonormal basis -/

noncomputable section
namespace BoundaryDomains.Forms

open RankCost Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {d : ℕ} {A B C D : Sq d}

theorem unitary_offset {V : Sq d} (hv : Vᴴ * V = 1) (B : Sq d) :
    pull V (offset B) = offset (pull V B) := by
  have hh : V*Vᴴ = 1 := mul_eq_one_comm.mp hv
  have hs : pull V 1 = 1 := by rw [pull,Matrix.mul_one,hv]
  have he : (1+pull V B)⁻¹ = pull V (1+B)⁻¹ := by
    have ht : 1+pull V B = pull V (1+B) := by rw [pull_add,hs]
    rw [ht,pull,Matrix.mul_inv_rev,Matrix.mul_inv_rev,Matrix.inv_eq_right_inv hh,
      Matrix.inv_eq_right_inv hv,pull,Matrix.mul_assoc]
  rw [offset,pull_sub,pull_sub,hs,offset,he]

theorem center_contraction [NeZero d] (ha : A.PosDef) (hb : B.PosDef) :
    (relativeTangent A B).IsHermitian ∧ ‖relativeTangent A B‖ ≤ 1 := by
  obtain ⟨h,k,_⟩ := offset_bounds (pull_positive (sqrt_frame ha).2.1 hb)
  rw [tangent_offset ha]
  exact ⟨h,k⟩

end BoundaryDomains.Forms
