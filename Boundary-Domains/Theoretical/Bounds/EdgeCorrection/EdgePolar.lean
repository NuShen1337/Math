import Theoretical.Bounds.EdgeCorrection.EdgeRoot
import Theoretical.Foundations.Coefficients.Alignment

/-! # A common polar unitary for the two ends of a square block -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix Finset Unitary
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {n d k m : ℕ} {X Y Z A H P Q : Square n} {w t : ℝ}

theorem polar_align (A : Square n) :
    ∃ U : unitary (Square n), U.val * rowRoot Aᴴ = A := by
  have h : (rowRoot Aᴴ)ᴴ * rowRoot Aᴴ = Aᴴ*A := by
    rw [root_gram,conjTranspose_conjTranspose]
  obtain ⟨U,_,he⟩ := Alignment.align (F:=.complex) (by simp [Coeff.admits])
    (by simp [Coeff.admits]) h
  exact ⟨U,he⟩

theorem polar_exchange (U : unitary (Square n)) (ha : U.val * rowRoot Aᴴ = A) :
    rowRoot A = U.val * rowRoot Aᴴ * U.valᴴ := by
  have hp := ((root_nonnegative Aᴴ).posSemidef.mul_mul_conjTranspose_same U.val).nonneg
  apply (CFC.sqrt_eq_iff _ _ (posSemidef_self_mul_conjTranspose A).nonneg hp).mpr
  have hh : rowRoot Aᴴ * U.valᴴ = Aᴴ := by
    simpa only [conjTranspose_mul,root_star] using congrArg conjTranspose ha
  have hu : U.valᴴ * U.val = 1 := by rw [← star_eq_conjTranspose,coe_star_mul_self]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U.valᴴ U.val,hu,Matrix.one_mul,hh,← Matrix.mul_assoc,ha]

theorem polar_orthogonal (U : unitary (Square n)) (ha : U.val * rowRoot Aᴴ = A)
    (hz : A*A = 0) :
    CFC.sqrt (rowRoot Aᴴ) * U.val * CFC.sqrt (rowRoot Aᴴ) = 0 := by
  let R := CFC.sqrt (rowRoot Aᴴ)
  have hr : Rᴴ = R := (CFC.sqrt_nonneg _).posSemidef.isHermitian.eq
  have hs : R*R = rowRoot Aᴴ := CFC.sqrt_mul_sqrt_self _ (root_nonnegative _)
  have hx : rowRoot Aᴴ * A = 0 := by
    rw [← conjTranspose_mul_self_eq_zero,conjTranspose_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc (rowRoot Aᴴ)ᴴ,root_gram,conjTranspose_conjTranspose,
      Matrix.mul_assoc,hz,Matrix.mul_zero,Matrix.mul_zero]
  have hy : R*A = 0 := by
    rw [← conjTranspose_mul_self_eq_zero,conjTranspose_mul,hr,Matrix.mul_assoc,
      ← Matrix.mul_assoc R,hs,hx,Matrix.mul_zero]
  have hv : R*U.val*R = 0 := by
    rw [← self_mul_conjTranspose_eq_zero,conjTranspose_mul,hr,← Matrix.mul_assoc,
      Matrix.mul_assoc (R*U.val) R,hs,Matrix.mul_assoc R U.val,ha,hy,Matrix.zero_mul]
  exact hv

end BoundaryDomains.Bounds.Spectral
