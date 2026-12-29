import Theoretical.Foundations.Costs.SupportBasis
import Theoretical.Foundations.Coefficients.Gram
import Mathlib.Analysis.Matrix.Order

/-! # Factoring a feasible matrix on its support over ℝ or ℂ -/

noncomputable section
namespace BoundaryDomains.Bounds.Reduction

open Matrix Module Unitary
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {K : Type} [RCLike K] {d m n q : ℕ} {A B H : Block K d d}

theorem rank_factor (ha : A.PosSemidef) :
    ∃ X : Block K d A.rank, A = X*Xᴴ := by
  classical
  let R := CFC.sqrt A
  have hr : Rᴴ*R=A := by
    rw [(CFC.sqrt_nonneg A).posSemidef.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self A ha.nonneg
  obtain ⟨ι,a,hi,hsp,hli⟩ := exists_linearIndependent' K R.col
  let : Fintype ι := Fintype.ofInjective a hi
  let B := R.submatrix id a
  have hu := gram_unit B hli
  let P := columnProjection B
  have hp := columnProjection_proj B hu
  have h₁ : B.mulVecLin.range = R.mulVecLin.range := by
    rw [range_mulVecLin,range_mulVecLin]
    exact hsp
  have h₂ : P.mulVecLin.range = B.mulVecLin.range := by
    apply le_antisymm
    · unfold P columnProjection
      rw [Matrix.mul_assoc,mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    · have h := congrArg Matrix.mulVecLin (columnProjection_fix B hu)
      rw [mulVecLin_mul] at h
      have he := LinearMap.range_comp_le_range B.mulVecLin P.mulVecLin
      exact h ▸ he
  have he : P*R = R := by
    refine ext_of_mulVec_single fun i => ?_
    rw [← Matrix.mulVec_mulVec]
    obtain ⟨x,hx⟩ := (show R *ᵥ Pi.single i 1 ∈ B.mulVecLin.range by
      rw [h₁]; exact ⟨_,rfl⟩)
    rw [mulVecLin_apply] at hx
    rw [← hx,mulVec_mulVec,show P*B=B from columnProjection_fix B hu]
  have ht : P.rank = A.rank := by
    calc
      P.rank = R.rank := by rw [rank,rank,h₂,h₁]
      _ = A.rank := by rw [← hr,rank_conjTranspose_mul_self]
  have h := hp.basis
  change ∃ Z : Block K d P.rank, Zᴴ*Z=1 ∧ Z*Zᴴ=P at h
  rw [ht] at h
  obtain ⟨Z,_,hz⟩ := h
  refine ⟨Rᴴ*Z,?_⟩
  rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
    ← Matrix.mul_assoc Z,hz,he,hr]

end BoundaryDomains.Bounds.Reduction
