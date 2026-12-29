import Theoretical.Foundations.Coefficients.ColumnSupport
import Theoretical.Bounds.Compression.Minimum

/-! # Quantitative injectivity for a perturbation of an isometry -/

noncomputable section
namespace BoundaryDomains.GridCost

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d r m n b N : ℕ} {A B : Block ℂ d r} {P Q : Square d}
variable {V : Type*} {E : V → V → Prop} {η z τ : ℝ}

theorem left_estimate (ha : Aᴴ*A = 1) (he : ‖A-B‖ ≤ 1/2) (X : Block ℂ r n) :
    ‖X‖ ≤ 2*‖B*X‖ := by
  have h : ‖Aᴴ‖ ≤ 1 := by rw [l2_opNorm_conjTranspose]; exact Bounds.ortho_norm ha
  have ht : ‖X‖ ≤ ‖A*X‖ := by
    have hi := (l2_opNorm_mul Aᴴ (A*X)).trans (mul_le_of_le_one_left (norm_nonneg _) h)
    rwa [← Matrix.mul_assoc,ha,Matrix.one_mul] at hi
  have hu : ‖(A-B)*X‖ ≤ (1/2:ℝ)*‖X‖ :=
    (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))
  have hv := norm_add_le ((A-B)*X) (B*X)
  rw [Matrix.sub_mul,sub_add_cancel] at hv
  rw [Matrix.sub_mul] at hu
  linarith

theorem close_injective (ha : Aᴴ*A = 1) (he : ‖A-B‖ ≤ 1/2) :
    LinearIndependent ℂ B.col := by
  obtain ⟨Q,D,_,_,_,hq,hd,_⟩ :=
    Factor.range_matrix (F := .complex) (A := B) (fun _ _ => trivial)
  have hi : D*B=1 := by
    have h := left_estimate ha he (D*B-1)
    rw [Matrix.mul_sub,← Matrix.mul_assoc,hd,hq,Matrix.mul_one,sub_self,norm_zero,
      mul_zero,norm_le_zero_iff,sub_eq_zero] at h
    exact h
  apply Matrix.mulVec_injective_iff.mp
  intro x y h
  have hh := congrArg (fun z => D *ᵥ z) h
  simpa only [mulVec_mulVec,hi,one_mulVec] using hh

theorem integral_injective (ha : Aᴴ*A = 1)
    (he : ‖A-(N:ℂ)⁻¹ • B‖ ≤ 1/2) : IsUnit (Bᴴ*B).det := by
  apply gram_unit
  apply Matrix.mulVec_injective_iff.mp
  intro x y h
  apply (Matrix.mulVec_injective_iff.mpr (close_injective ha he))
  simp only [smul_mulVec,h]

end BoundaryDomains.GridCost
