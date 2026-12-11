import Theoretical.Hierarchy.Field.BinaryResidueInterpolationModel
import Theoretical.Hierarchy.Field.BinaryResidueEncoding
import Theoretical.Hierarchy.Field.CoordinateSumCheck

open scoped BigOperators Polynomial
open Polynomial

namespace NPOracle.BinaryResidue

open BinaryIrreducible LocalArithmetization

theorem quotient_subtract {h : Nat} (modulus a b : Coefficients h) :
    quotientValue modulus (subtract a b) = quotientValue modulus a - quotientValue modulus b := by
  have hsub : polynomialOfVector h (subtract a b) = polynomialOfVector h a - polynomialOfVector h b := by
    ext i
    rw [coeff_sub, polynomial_of_vector_coeff, polynomial_of_vector_coeff, polynomial_of_vector_coeff]
    by_cases hi : i < h <;> simp [hi, subtract]
  simp only [quotientValue, hsub, map_sub]

private theorem quotient_sum_codes {h : Nat} (modulus : Coefficients h) (xs : List (Coefficients h)) :
    quotientValue modulus (sumCodes xs) = (xs.map (quotientValue modulus)).sum := by
  induction xs with
  | nil => exact quotient_zero modulus
  | cons a xs ih =>
    change quotientValue modulus (add a (sumCodes xs)) = quotientValue modulus a + (xs.map (quotientValue modulus)).sum
    rw [quotient_add, ih]

theorem quotient_product_codes {h : Nat} (hh : 0 < h) (modulus : Coefficients h)
    (xs : List (Coefficients h)) :
    quotientValue modulus (productCodes modulus xs) = (xs.map (quotientValue modulus)).prod := by
  induction xs with
  | nil => exact quotient_one hh modulus
  | cons a xs ih =>
    let rest := productCodes modulus xs
    change quotientValue modulus (multiply modulus a rest) = quotientValue modulus a * (xs.map (quotientValue modulus)).prod
    have hm : quotientValue modulus (multiply modulus a rest) = quotientValue modulus a * quotientValue modulus rest :=
      quotient_multiply hh modulus a rest
    rw [hm, show rest = productCodes modulus xs from rfl, ih]

/-- Encoded interpolation evaluates to the same value as the polynomial
used by the sum-check model. -/
theorem quotient_interpolate_value {h D : Nat} (hh : 0 < h) (modulus : Coefficients h)
    [Fact (Irreducible (monicCandidate h modulus))]
    (nodes samples : Fin (D + 1) → Coefficients h) (point : Coefficients h) :
    quotientValue modulus (interpolateValue modulus nodes samples point) =
      (sampleInterpolation (fun i => quotientValue modulus (nodes i)) (fun i => quotientValue modulus (samples i))).eval
        (quotientValue modulus point) := by
  let value := quotientValue modulus
  let factor (i j : Fin (D + 1)) := (value (nodes i) - value (nodes j))⁻¹ * (value point - value (nodes j))
  have hmul (a b : Coefficients h) : value (multiply modulus a b) = value a * value b := quotient_multiply hh modulus a b
  have hprod (i : Fin (D + 1)) :
      value (productCodes modulus (List.ofFn fun j : Fin (D + 1) =>
        if j = i then oneCoeffs h else multiply modulus (inverse modulus (subtract (nodes i) (nodes j)))
          (subtract point (nodes j)))) = ∏ j ∈ Finset.univ.erase i, factor i j := by
    change quotientValue modulus _ = _
    rw [quotient_product_codes hh, List.map_ofFn, List.prod_ofFn]
    have hp (j : Fin (D + 1)) : value (if j = i then oneCoeffs h else multiply modulus
        (inverse modulus (subtract (nodes i) (nodes j))) (subtract point (nodes j))) =
          if j = i then 1 else factor i j := by
      change quotientValue modulus _ = _
      by_cases hj : j = i
      · simp [hj, quotient_one hh]
      · rw [ite_eq_right hj, ite_eq_right hj]
        rw [show quotientValue modulus (multiply modulus _ _) = _ from hmul _ _]
        simp only [factor, value, quotient_inverse hh, quotient_subtract]
    change (∏ j, value _) = _
    simp_rw [hp]
    rw [← Finset.prod_erase_mul Finset.univ (fun j => if j = i then 1 else factor i j)
      (Finset.mem_univ i), ite_eq_left rfl, mul_one]
    exact Finset.prod_congr rfl (fun j hj => ite_eq_right (Finset.mem_erase.mp hj).1)
  rw [interpolateValue, quotient_sum_codes, List.map_ofFn, List.sum_ofFn]
  rw [sampleInterpolation, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  change value (multiply modulus (samples i) _) = _
  rw [hmul, hprod]
  simp [factor, value, Polynomial.eval_prod]

end NPOracle.BinaryResidue
