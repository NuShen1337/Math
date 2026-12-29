import Theoretical.Bounds.MarkedFrames.FrameChange
import Theoretical.Bounds.EdgeCorrection.EdgeNorm

/-! # Transporting an edge correction to ambient column coordinates -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix Finset Unitary
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {n d k m : ℕ} {X Y Z A H P Q : Square n} {w t : ℝ}

variable {U : Block ℂ n m} {W : Block ℂ n k}

theorem lifted_root (hu : Uᴴ*U = 1) (hw : Wᴴ*W = 1) (B : Block ℂ m k) :
    rowRoot (U*B*Wᴴ) = U*rowRoot B*Uᴴ := by
  have hp := ((root_nonnegative B).posSemidef.mul_mul_conjTranspose_same U).nonneg
  apply (CFC.sqrt_eq_iff _ _ (posSemidef_self_mul_conjTranspose _).nonneg hp).mpr
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U,hu,Matrix.one_mul,← Matrix.mul_assoc (rowRoot B),
    root_square,← Matrix.mul_assoc Wᴴ W,hw,Matrix.one_mul,Matrix.mul_assoc]

theorem lifted_trace (hu : Uᴴ*U = 1) (hw : Wᴴ*W = 1) (B : Block ℂ m k) :
    (rowRoot (U*B*Wᴴ)ᴴ).trace = (rowRoot Bᴴ).trace := by
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
    lifted_root hw hu,trace_mul_cycle,hw,Matrix.one_mul]

theorem lifted_norm (hu : Uᴴ*U = 1) (hw : Wᴴ*W = 1) (B : Block ℂ m k) :
    ‖U*B*Wᴴ‖ = ‖B‖ := by
  rw [Anchor.norm_isometric_right hw,Anchor.norm_isometric_left hu]

theorem disjoint_square (ho : Wᴴ*U = 0) (B : Block ℂ m k) :
    U*B*Wᴴ * (U*B*Wᴴ) = 0 := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Wᴴ U,ho,Matrix.zero_mul,Matrix.mul_zero,Matrix.mul_zero]

theorem lifted_addition (hu : Uᴴ*U = 1) (hw : Wᴴ*W = 1) (B : Block ℂ m k) :
    edgeAddition (U*B*Wᴴ) =
      U*rowRoot B*Uᴴ + W*rowRoot Bᴴ*Wᴴ - (U*B*Wᴴ + W*Bᴴ*Uᴴ) := by
  rw [edgeAddition,lifted_root hu hw,conjTranspose_mul,conjTranspose_mul,
    conjTranspose_conjTranspose,← Matrix.mul_assoc W Bᴴ,lifted_root hw hu]

end BoundaryDomains.Bounds.Spectral
