import Statement.Inverse.TraceGate.TraceGateData
import Theoretical.Foundations.Coefficients.ColumnSupport
import Theoretical.Foundations.Corners.ResidualVertex

/-! # The projection onto the fixed space of a matrix -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem one_space (S : Square d) :
    ∃ Q B : Square d, OneSpace S Q ∧ 1-Q = B*(1-S) := by
  obtain ⟨R,D,hr,_,_,ha,hb,_⟩ := Factor.range_matrix (A := (1-S)ᴴ)
    (F := .complex) (fun _ _ => trivial)
  have hu := congrArg Matrix.conjTranspose ha
  rw [conjTranspose_mul,hr.hermitian,conjTranspose_conjTranspose] at hu
  have hv := congrArg Matrix.conjTranspose hb
  rw [conjTranspose_mul,hr.hermitian,conjTranspose_conjTranspose] at hv
  refine ⟨1-R,Dᴴ,⟨Residual.complement hr,?_,?_⟩,by rw [sub_sub_cancel,hv]⟩
  · have hz : (1-S)*(1-R)=0 := by rw [Matrix.mul_sub,Matrix.mul_one,hu,sub_self]
    rw [Matrix.sub_mul,Matrix.one_mul] at hz
    exact (sub_eq_zero.mp hz).symm
  · intro v h
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,← hv,← Matrix.mulVec_mulVec,Matrix.sub_mulVec,
      Matrix.one_mulVec,h,sub_self,Matrix.mulVec_zero,sub_zero]

theorem OneSpace.right {S Q : Square d} (hq : OneSpace S Q) :
    meanSign S * Q = Q := by
  rw [meanSign,Matrix.smul_mul,Matrix.add_mul,Matrix.one_mul,hq.2.1,← two_smul ℂ Q,
    inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

theorem OneSpace.left {S Q : Square d} (hq : OneSpace S Q) (hs : S ∈ unitary (Square d)) :
    Q * meanSign S = Q := by
  have hu : Sᴴ * Q = Q := by
    have h := congrArg (Sᴴ * ·) hq.2.1
    rw [← Matrix.mul_assoc,show Sᴴ*S=1 from hs.1,Matrix.one_mul] at h
    exact h.symm
  have hv := congrArg Matrix.conjTranspose hu
  rw [conjTranspose_mul,conjTranspose_conjTranspose,hq.1.hermitian] at hv
  rw [meanSign,Matrix.mul_smul,Matrix.mul_add,Matrix.mul_one,hv,← two_smul ℂ Q,
    inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

end BoundaryDomains.RankRing
