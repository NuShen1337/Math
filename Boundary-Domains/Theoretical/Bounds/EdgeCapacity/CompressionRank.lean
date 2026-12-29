import Theoretical.Bounds.EdgeCapacity.ScaledGram

/-! # Normalized rank and trace of the positive square -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem normalized_rank (hk : 0 < k) (M : Square s) :
    (normalizedSquare k M).rank = M.rank := by
  rw [normalizedSquare,rank_self_mul_conjTranspose,shrink,rank_scale _ (inv_ne_zero _)]
  exact_mod_cast hk.ne'

theorem normalized_trace (k : ℕ) (M : Square s) :
    (normalizedSquare k M).trace.re = (Mᴴ*M).trace.re / (k:ℝ)^2 := by
  rw [normalizedSquare,trace_mul_comm,shrink,conjTranspose_smul,Matrix.smul_mul,
    Matrix.mul_smul,trace_smul,trace_smul,star_inv₀,star_natCast,smul_eq_mul,smul_eq_mul]
  rw [← Complex.ofReal_natCast,← Complex.ofReal_inv,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  rw [div_eq_mul_inv,← mul_assoc,← pow_two,inv_pow,mul_comm]

end BoundaryDomains.Bounds.Capacity
