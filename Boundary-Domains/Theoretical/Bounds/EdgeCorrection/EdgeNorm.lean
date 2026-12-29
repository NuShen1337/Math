import Theoretical.Bounds.EdgeCorrection.EdgePolar

/-! # A rectangular square root of the positive correction -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix Finset Unitary
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {n d k m : ℕ} {X Y Z A H P Q : Square n} {w t : ℝ}

theorem addition_factor (U : unitary (Square n)) (ha : U.val * rowRoot Aᴴ = A) :
    let B := (1-U.val)*CFC.sqrt (rowRoot Aᴴ)
    B*Bᴴ = edgeAddition A := by
  let R := CFC.sqrt (rowRoot Aᴴ)
  have hr : Rᴴ = R := (CFC.sqrt_nonneg _).posSemidef.isHermitian.eq
  have hs : R*R = rowRoot Aᴴ := CFC.sqrt_mul_sqrt_self _ (root_nonnegative _)
  have hh : rowRoot Aᴴ * U.valᴴ = Aᴴ := by
    simpa only [conjTranspose_mul,root_star] using congrArg conjTranspose ha
  change (1-U.val)*R*((1-U.val)*R)ᴴ = _
  rw [conjTranspose_mul,hr,← Matrix.mul_assoc,Matrix.mul_assoc (1-U.val) R,hs,
    conjTranspose_sub,conjTranspose_one,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,
    Matrix.mul_one,Matrix.sub_mul,hh,← polar_exchange U ha,ha,edgeAddition]
  abel

theorem addition_gram (U : unitary (Square n)) (ha : U.val * rowRoot Aᴴ = A) (hz : A*A = 0) :
    let B := (1-U.val)*CFC.sqrt (rowRoot Aᴴ)
    Bᴴ*B = (2:ℝ) • rowRoot Aᴴ := by
  let R := CFC.sqrt (rowRoot Aᴴ)
  have hr : Rᴴ = R := (CFC.sqrt_nonneg _).posSemidef.isHermitian.eq
  have hs : R*R = rowRoot Aᴴ := CFC.sqrt_mul_sqrt_self _ (root_nonnegative _)
  have hx : R*U.val*R = 0 := polar_orthogonal U ha hz
  have hy : R*U.valᴴ*R = 0 := by
    simpa only [conjTranspose_mul,hr,conjTranspose_zero,← Matrix.mul_assoc] using
      congrArg conjTranspose hx
  have hu : U.valᴴ*U.val = 1 := by rw [← star_eq_conjTranspose,coe_star_mul_self]
  change ((1-U.val)*R)ᴴ*((1-U.val)*R) = _
  rw [conjTranspose_mul,hr,conjTranspose_sub,conjTranspose_one,
    ← Matrix.mul_assoc,Matrix.mul_assoc R,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,
    Matrix.one_mul,hu,Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_one,
    Matrix.sub_mul,Matrix.sub_mul,Matrix.sub_mul,hs,hx,hy,two_smul]
  abel

theorem addition_positive (A : Square n) : 0 ≤ edgeAddition A := by
  obtain ⟨U,hU⟩ := polar_align A
  rw [← addition_factor U hU]
  exact (posSemidef_self_mul_conjTranspose _).nonneg

theorem addition_norm (hz : A*A = 0) : ‖edgeAddition A‖ = 2*‖A‖ := by
  obtain ⟨U,hU⟩ := polar_align A
  let B := (1-U.val)*CFC.sqrt (rowRoot Aᴴ)
  have he : B*Bᴴ = edgeAddition A := addition_factor U hU
  have hg : Bᴴ*B = (2:ℝ) • rowRoot Aᴴ := addition_gram U hU hz
  have hn : ‖B*Bᴴ‖ = ‖Bᴴ*B‖ := by
    have h := l2_opNorm_conjTranspose_mul_self Bᴴ
    rw [conjTranspose_conjTranspose,l2_opNorm_conjTranspose] at h
    exact h.trans (l2_opNorm_conjTranspose_mul_self B).symm
  rw [← he,hn,hg,norm_smul,root_norm,l2_opNorm_conjTranspose]
  norm_num

theorem addition_trace (hz : A*A = 0) :
    (edgeAddition A).trace.re = 2*(rowRoot Aᴴ).trace.re := by
  obtain ⟨U,hU⟩ := polar_align A
  let B := (1-U.val)*CFC.sqrt (rowRoot Aᴴ)
  have he : B*Bᴴ = edgeAddition A := addition_factor U hU
  have hg : Bᴴ*B = (2:ℝ) • rowRoot Aᴴ := addition_gram U hU hz
  rw [← he,trace_mul_comm,hg,trace_smul]
  simp

end BoundaryDomains.Bounds.Spectral
