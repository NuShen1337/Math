import Theoretical.Bounds.SchurArithmetic.RawBounds

/-! # Cross products and the extra bit for a sum or a difference -/

noncomputable section
namespace BoundaryDomains.Bounds.Schur

open Matrix Finset
open scoped Matrix ComplexOrder
variable {V : Type} {M : Data V} {k i j : V}

variable {x y : ℚ} {B C : ℕ}

theorem raw_sum (hx : width x ≤ B) (hy : width y ≤ C) :
    Fits (rawAdd x y) (B+C+1) := by
  refine two_products _ (mul_ne_zero (den_nonzero x) (den_nonzero y)) ?_
    (integer_product (width_le_iff.mp hx).1 (integer_den hy))
    (integer_product (integer_den hx) (width_le_iff.mp hy).1)
    (integer_product (integer_den hx) (integer_den hy))
  have ha : (x.den:ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have hb : (y.den:ℚ) ≠ 0 := by exact_mod_cast y.den_ne_zero
  simp only [rawAdd,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  rw [← div_add_div _ _ ha hb,Rat.num_div_den,Rat.num_div_den]

theorem raw_difference (hx : width x ≤ B) (hy : width y ≤ C) :
    Fits (rawSub x y) (B+C+1) := by
  refine two_products _ (mul_ne_zero (den_nonzero x) (den_nonzero y)) ?_
    (integer_product (width_le_iff.mp hx).1 (integer_den hy)) ?_
    (integer_product (integer_den hx) (integer_den hy))
  · have ha : (x.den:ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
    have hb : (y.den:ℚ) ≠ 0 := by exact_mod_cast y.den_ne_zero
    simp only [rawSub,Int.cast_add,Int.cast_neg,Int.cast_mul,Int.cast_natCast]
    rw [← sub_eq_add_neg,← div_sub_div _ _ ha hb,Rat.num_div_den,Rat.num_div_den]
  · simp only [rawSub,Int.natAbs_neg]
    exact integer_product (integer_den hx) (width_le_iff.mp hy).1

end BoundaryDomains.Bounds.Schur
