import Paper.Inverse.TraceAlgebra.MeanTrace

/-! # The trace cross term of a unitary commutator -/

noncomputable section
namespace BoundaryDomains.Tracial

open Filter Topology Matrix Program Finset Unitary
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {d : ℕ}

theorem commutator_term (A : Square d) (U : unitary (Square d)) :
    hsSquare (A*U.val - U.val*A) =
      2*hsSquare A - 2*(Aᴴ * (U.val*A*star U.val)).trace.re/d := by
  let X := A*U.val
  let Y := U.val*A
  have hx : (Xᴴ*X).trace = (Aᴴ*A).trace := by
    rw [show X=A*U.val from rfl,conjTranspose_mul,← Matrix.mul_assoc,trace_mul_cycle,
      ← Matrix.mul_assoc,show U.val*U.valᴴ = 1 from U.property.2,Matrix.one_mul]
  have hy : (Yᴴ*Y).trace = (Aᴴ*A).trace := by
    rw [show Y=U.val*A from rfl,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc U.valᴴ,
      show U.valᴴ*U.val = 1 from U.property.1,Matrix.one_mul]
  have he : (Yᴴ*X).trace.re = (Xᴴ*Y).trace.re := by
    have hc := trace_conjTranspose (Xᴴ*Y)
    rw [conjTranspose_mul,conjTranspose_conjTranspose] at hc
    rw [hc]
    rfl
  have ht : (Xᴴ*Y).trace = (Aᴴ * (U.val*A*star U.val)).trace := by
    rw [show X=A*U.val from rfl,show Y=U.val*A from rfl,
      conjTranspose_mul,Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc]
    rfl
  change hsSquare (X-Y) = _
  rw [hsSquare,hsSquare,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.mul_sub,trace_sub,trace_sub,trace_sub,Complex.sub_re,
    Complex.sub_re,Complex.sub_re,hx,hy,he,ht]
  ring

theorem scalar_cross [NeZero d] (A : Square d) (n : ℕ) :
    (Aᴴ * (((n:ℂ)*mean A) • (1:Square d))).trace.re = n*‖mean A‖^2*d := by
  have h : A.trace = mean A * d := by
    rw [mean,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne d))]
  rw [Matrix.mul_smul,Matrix.mul_one,trace_smul,trace_conjTranspose,smul_eq_mul,h,
    Complex.star_def,map_mul,map_natCast,← mul_assoc,mul_assoc (n:ℂ),Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  simp only [Complex.mul_re,Complex.mul_im,Complex.natCast_re,Complex.natCast_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

end BoundaryDomains.Tracial
