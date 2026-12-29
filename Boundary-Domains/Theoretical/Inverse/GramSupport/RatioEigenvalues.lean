import Statement.Inverse.GramSupport.RatioPolynomial

/-! # The four rational polynomials have the right value at zero and away from it -/

noncomputable section
namespace BoundaryDomains.Factor

open Matrix Polynomial Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder ComplexConjugate Classical

variable {F : Coeff} {d : ℕ} {A M : Square d} {f : Fin 4 → ℚ[X]} {t : ℝ}

theorem onRange_zero (f : Fin 4 → ℚ[X]) (i : Fin 4) : eval 0 (onRange f i) = 0 := by
  simp [onRange]

theorem range_factor (ht : aeval t (pricePolynomial f) = 0) (hne : t ≠ 0) :
    (1 + aeval t (fourSum f))*t = 1 := by
  have h : t * ((1 + aeval t (fourSum f))*t - 1) = 0 := by
    simp only [pricePolynomial,map_sub,map_mul,map_add,map_one,map_pow,aeval_X] at ht
    simp only [fourSum,map_add,map_pow]
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hne)

theorem onRange_value (ht : aeval t (pricePolynomial f) = 0) :
    aeval t (fourSum (onRange f)) = (1-t)/t := by
  by_cases he : t = 0
  · subst t
    simp [fourSum,onRange]
  have h := range_factor ht he
  have he' (i : Fin 4) : aeval t (onRange f i) = aeval t (f i) := by
    rw [onRange,map_mul,map_mul,map_add,map_one,aeval_X,mul_assoc,h,mul_one]
  have hh : aeval t (fourSum (onRange f)) = aeval t (fourSum f) := by
    simp only [fourSum,map_add,map_pow,he']
  rw [hh,eq_div_iff he]
  linarith

end BoundaryDomains.Factor
