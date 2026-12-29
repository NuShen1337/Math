import Theoretical.Bounds.SchurArithmetic.RawBounds

/-! # Unreduced products and quotients use at most the sum of the operand lengths -/

noncomputable section
namespace BoundaryDomains.Bounds.Schur

open Matrix Finset
open scoped Matrix ComplexOrder
variable {V : Type} {M : Data V} {k i j : V}

variable {x y : ℚ} {B C : ℕ}

theorem raw_product (hx : width x ≤ B) (hy : width y ≤ C) :
    Fits (rawMul x y) (B+C) := by
  refine one_product _ rfl (mul_ne_zero (den_nonzero x) (den_nonzero y)) ?_
    (integer_product (width_le_iff.mp hx).1 (width_le_iff.mp hy).1)
    (integer_product (integer_den hx) (integer_den hy))
  simp only [rawMul,Int.cast_mul,Int.cast_natCast,← div_mul_div_comm,Rat.num_div_den]

theorem raw_quotient (hx : width x ≤ B) (hy : width y ≤ C) (hn : y ≠ 0) :
    Fits (rawDiv x y) (B+C) := by
  refine one_product _ rfl (mul_ne_zero (den_nonzero x) (Rat.num_ne_zero.mpr hn)) ?_
    (integer_product (width_le_iff.mp hx).1 (integer_den hy))
    (integer_product (integer_den hx) (width_le_iff.mp hy).1)
  simp only [rawDiv,Int.cast_mul,Int.cast_natCast]
  rw [← div_mul_div_comm,Rat.num_div_den,← inv_div (y.num:ℚ) (y.den:ℚ),
    Rat.num_div_den,div_eq_mul_inv]

end BoundaryDomains.Bounds.Schur
