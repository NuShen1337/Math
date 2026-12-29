import Theoretical.Bounds.EdgeCorrection.EdgeLift
import Theoretical.Bounds.EdgeCorrection.EdgeNorm
import Theoretical.Bounds.EdgeCorrection.SingularTrace

/-! # The positive edge correction has the claimed norm and trace -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix Finset Unitary
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {n d k m : ℕ} {X Y Z A H P Q : Square n} {w t : ℝ}

theorem edge_pair {U : Block ℂ n m} {W : Block ℂ n k} (hu : Uᴴ*U = 1)
    (hw : Wᴴ*W = 1) (ho : Wᴴ*U = 0) (B : Block ℂ m k) :
    let C := U*rowRoot B*Uᴴ + W*rowRoot Bᴴ*Wᴴ - (U*B*Wᴴ+W*Bᴴ*Uᴴ)
    C.PosSemidef ∧ ‖C‖ = 2*‖B‖ ∧ C.trace.re = 2*∑ i, singularList B i ∧
      Uᴴ*C*W = -B := by
  have hz := disjoint_square ho B
  have hn := (addition_norm hz).trans (congrArg (fun x : ℝ => 2*x) (lifted_norm hu hw B))
  have ht := addition_trace hz
  rw [lifted_trace hu hw,singular_trace] at ht
  have hp := (addition_positive (U*B*Wᴴ)).posSemidef
  rw [lifted_addition hu hw] at hn ht hp
  refine ⟨hp,hn,ht,?_⟩
  have h₁ : Uᴴ*W = 0 := by
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_zero] using
      congrArg conjTranspose ho
  simp only [Matrix.mul_sub,Matrix.mul_add,Matrix.sub_mul,Matrix.add_mul,
    Matrix.mul_assoc,h₁,hw,Matrix.mul_zero,Matrix.mul_one]
  rw [← Matrix.mul_assoc Uᴴ W,h₁,← Matrix.mul_assoc Uᴴ U,hu]
  simp

end BoundaryDomains.Bounds.Spectral
