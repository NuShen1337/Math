import Theoretical.Hierarchy.Field.BinaryResidueModel
import Theoretical.Hierarchy.Field.BinaryIrreducible
import Mathlib.RingTheory.AdjoinRoot

open scoped Polynomial
open Polynomial

namespace NPOracle.BinaryResidue

open BinaryIrreducible

private theorem lower_coeff_correct {h : Nat} (v : Coefficients h) (k : Nat) :
    lowerCoeff v k = (polynomialOfVector h v).coeff k := by
  rw [polynomial_of_vector_coeff]
  rfl

private theorem product_coeff_correct {h : Nat} (a b : Coefficients h) (k : Nat) :
    productCoeff a b k = (polynomialOfVector h a * polynomialOfVector h b : (ZMod 2)[X]).coeff k := by
  rw [productCoeff, List.sum_ofFn, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      (polynomialOfVector h a).coeff i * (polynomialOfVector h b).coeff j) k, Finset.sum_range]
  simp only [lower_coeff_correct]

private noncomputable def cancelTerm {h : Nat} (modulus : Coefficients h) (shift : Nat)
    (p : (ZMod 2)[X]) : (ZMod 2)[X] :=
  p - C (p.coeff (h + shift)) * (X ^ shift * monicCandidate h modulus)

private noncomputable def reducePolynomial {h : Nat} (modulus : Coefficients h) :
    Nat → (ZMod 2)[X] → (ZMod 2)[X]
  | 0, p => p
  | shift + 1, p => reducePolynomial modulus shift (cancelTerm modulus shift p)

private theorem cancel_coeff_correct {h : Nat} (modulus : Coefficients h) (shift : Nat)
    (p : (ZMod 2)[X]) (i : Nat) : cancelCoeff modulus shift p.coeff i = (cancelTerm modulus shift p).coeff i := by
  simp only [cancelCoeff, cancelTerm, coeff_sub, coeff_C_mul, coeff_X_pow_mul', encoded_coeff_correct]

private theorem reduce_coeffs_correct {h : Nat} (modulus : Coefficients h) (steps : Nat)
    (p : (ZMod 2)[X]) (i : Nat) : reduceCoeffs modulus steps p.coeff i = (reducePolynomial modulus steps p).coeff i := by
  induction steps generalizing p with
  | zero => rfl
  | succ step ih =>
    rw [reduceCoeffs, reducePolynomial, show cancelCoeff modulus step p.coeff = (cancelTerm modulus step p).coeff
      from funext (cancel_coeff_correct modulus step p), ih]

private theorem cancel_term_coeff_zero {h : Nat} (modulus : Coefficients h) (shift : Nat)
    (p : (ZMod 2)[X]) (hbound : ∀ i, h + shift + 1 ≤ i → p.coeff i = 0) :
    ∀ i, h + shift ≤ i → (cancelTerm modulus shift p).coeff i = 0 := by
  intro i hi
  rw [← cancel_coeff_correct]
  simp only [cancelCoeff, ite_eq_left (show shift ≤ i by omega)]
  by_cases he : i = h + shift
  · simp [he, encodedCoeff]
  · have hsub : h < i - shift := by omega
    rw [hbound i (by omega)]
    simp [encodedCoeff, Nat.not_lt.mpr hsub.le, Nat.ne_of_gt hsub]

private theorem reduce_polynomial_coeff_zero {h : Nat} (modulus : Coefficients h) (steps : Nat)
    (p : (ZMod 2)[X]) (hbound : ∀ i, h + steps ≤ i → p.coeff i = 0) :
    ∀ i, h ≤ i → (reducePolynomial modulus steps p).coeff i = 0 := by
  induction steps generalizing p with
  | zero => simpa [reducePolynomial] using hbound
  | succ step ih =>
    rw [reducePolynomial]
    exact ih (cancelTerm modulus step p) (cancel_term_coeff_zero modulus step p (by simpa [Nat.add_assoc] using hbound))

private theorem cancel_term_remainder {h : Nat} (modulus : Coefficients h) (shift : Nat)
    (p : (ZMod 2)[X]) : (cancelTerm modulus shift p) %ₘ monicCandidate h modulus = p %ₘ monicCandidate h modulus := by
  apply modByMonic_eq_of_dvd_sub (monic_candidate h modulus)
  refine ⟨-(C (p.coeff (h + shift)) * X ^ shift), ?_⟩
  simp [cancelTerm]
  ring

private theorem reduce_polynomial_remainder {h : Nat} (modulus : Coefficients h) (steps : Nat) (p : (ZMod 2)[X]) :
    (reducePolynomial modulus steps p) %ₘ monicCandidate h modulus = p %ₘ monicCandidate h modulus := by
  induction steps generalizing p with
  | zero => rfl
  | succ step ih =>
    rw [reducePolynomial, ih, cancel_term_remainder]

/-- The coefficient algorithm returns exactly the monic remainder for
any input with degree below the specified initial bound. -/
theorem reduce_coefficients_remainder {h : Nat} (modulus : Coefficients h) (steps : Nat)
    (p : (ZMod 2)[X]) (hbound : ∀ i, h + steps ≤ i → p.coeff i = 0) :
    polynomialOfVector h (fun i => reduceCoeffs modulus steps p.coeff i) = p %ₘ monicCandidate h modulus := by
  let remainder := reducePolynomial modulus steps p
  have hz := reduce_polynomial_coeff_zero modulus steps p hbound
  have hdegree : remainder.degree < (monicCandidate h modulus).degree := by
    rw [degree_eq_natDegree (monic_candidate h modulus).ne_zero, candidate_nat_degree, degree_lt_iff_coeff_zero]
    exact hz
  have heq : polynomialOfVector h (fun i => reduceCoeffs modulus steps p.coeff i) = remainder := by
    ext i
    rw [polynomial_of_vector_coeff]
    by_cases hi : i < h
    · simpa only [dite_eq_left hi] using reduce_coeffs_correct modulus steps p i
    · rw [dite_eq_right hi, hz i (Nat.not_lt.mp hi)]
  rw [heq, ← (modByMonic_eq_self_iff (monic_candidate h modulus)).mpr hdegree]
  exact reduce_polynomial_remainder modulus steps p

/-- The modular product of two encoded residues agrees with polynomial
division by the selected monic modulus. -/
theorem evaluate_multiply_remainder {h : Nat} (hh : 0 < h) (modulus a b : Coefficients h) :
    polynomialOfVector h (multiply modulus a b) =
      (polynomialOfVector h a * polynomialOfVector h b) %ₘ monicCandidate h modulus := by
  let p := polynomialOfVector h a * polynomialOfVector h b
  have hcoeff : productCoeff a b = p.coeff := funext (product_coeff_correct a b)
  change polynomialOfVector h (fun i => reduceCoeffs modulus h (productCoeff a b) i) = _
  rw [hcoeff]
  apply reduce_coefficients_remainder
  intro i hi
  have hlt (v : Coefficients h) : (polynomialOfVector h v).natDegree < h := by
    by_cases hz : polynomialOfVector h v = 0
    · simp [hz, hh]
    · exact (natDegree_lt_iff_degree_lt hz).mpr (polynomial_of_vector_degree h v)
  apply coeff_eq_zero_of_natDegree_lt
  have hmul := natDegree_mul_le (p := polynomialOfVector h a) (q := polynomialOfVector h b)
  exact hmul.trans_lt (by have ha := hlt a; have hb := hlt b; omega)

/-- Evaluating encoded addition gives ordinary polynomial addition. -/
theorem evaluate_add {h : Nat} (a b : Coefficients h) :
    polynomialOfVector h (add a b) = polynomialOfVector h a + polynomialOfVector h b := by
  ext i
  rw [coeff_add, polynomial_of_vector_coeff, polynomial_of_vector_coeff, polynomial_of_vector_coeff]
  by_cases hi : i < h <;> simp [hi, add]

/-- Encoded multiplication agrees with multiplication in the quotient
field whenever the chosen monic polynomial is irreducible. The equality
already holds in the quotient ring for every encoded monic modulus. -/
theorem quotient_multiply {h : Nat} (hh : 0 < h) (modulus a b : Coefficients h) :
    AdjoinRoot.mk (monicCandidate h modulus) (polynomialOfVector h (multiply modulus a b)) =
      AdjoinRoot.mk (monicCandidate h modulus) (polynomialOfVector h a) *
      AdjoinRoot.mk (monicCandidate h modulus) (polynomialOfVector h b) := by
  rw [← map_mul, evaluate_multiply_remainder hh, AdjoinRoot.mk_eq_mk]
  refine ⟨-((polynomialOfVector h a * polynomialOfVector h b) /ₘ monicCandidate h modulus), ?_⟩
  rw [modByMonic_eq_sub_mul_div]
  ring

end NPOracle.BinaryResidue
