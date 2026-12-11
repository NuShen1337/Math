import Theoretical.Hierarchy.Field.BinaryResidueEncodingModel
import Theoretical.Hierarchy.Field.BinaryResidue

open scoped Polynomial
open Polynomial

namespace NPOracle.BinaryResidue

open BinaryIrreducible

private theorem vector_poly_injective (h : Nat) : Function.Injective (polynomialOfVector h) := by
  intro a b he
  funext i
  have hc := congrArg (fun p : (ZMod 2)[X] => p.coeff i.val) he
  simpa [polynomial_of_vector_coeff, i.isLt] using hc

/-- Every residue class has exactly one encoded coefficient vector. -/
theorem quotient_value_bijective {h : Nat} (modulus : Coefficients h) :
    Function.Bijective (quotientValue modulus) := by
  constructor
  · intro a b he
    apply vector_poly_injective h
    apply sub_eq_zero.mp
    have hdiv := (AdjoinRoot.mk_eq_mk (f := monicCandidate h modulus)).mp he
    apply eq_zero_of_dvd_of_degree_lt hdiv
    rw [degree_eq_natDegree (monic_candidate h modulus).ne_zero, candidate_nat_degree, degree_lt_iff_coeff_zero]
    intro i hi
    simp [coeff_sub, polynomial_of_vector_coeff, Nat.not_lt.mpr hi]
  · intro z
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
    let rem := p %ₘ monicCandidate h modulus
    let coeffs (i : Fin h) := rem.coeff i.val
    have hrem : rem.degree < h := by
      have hh := degree_modByMonic_lt p (monic_candidate h modulus)
      simpa [rem, degree_eq_natDegree (monic_candidate h modulus).ne_zero,
        candidate_nat_degree] using hh
    have hpoly : polynomialOfVector h coeffs = rem := by
      ext i
      rw [polynomial_of_vector_coeff]
      by_cases hi : i < h
      · simp [hi, coeffs]
      · rw [dite_eq_right hi, (degree_lt_iff_coeff_zero _ _).mp hrem i (Nat.not_lt.mp hi)]
    refine ⟨coeffs, ?_⟩
    rw [quotientValue, hpoly, AdjoinRoot.mk_eq_mk]
    refine ⟨-(p /ₘ monicCandidate h modulus), ?_⟩
    change (p %ₘ monicCandidate h modulus) - p = _
    rw [modByMonic_eq_sub_mul_div]
    ring

theorem quotient_add {h : Nat} (modulus a b : Coefficients h) :
    quotientValue modulus (add a b) = quotientValue modulus a + quotientValue modulus b := by
  simp only [quotientValue, evaluate_add, map_add]

theorem quotient_zero {h : Nat} (modulus : Coefficients h) : quotientValue modulus (fun _ => 0) = 0 := by
  have hz : polynomialOfVector h (fun _ => 0) = 0 := by
    ext i
    rw [polynomial_of_vector_coeff, coeff_zero]
    split <;> rfl
  rw [quotientValue, hz, map_zero]

theorem quotient_one {h : Nat} (hh : 0 < h) (modulus : Coefficients h) :
    quotientValue modulus (oneCoeffs h) = 1 := by
  have hone : polynomialOfVector h (oneCoeffs h) = 1 := by
    ext i
    rw [polynomial_of_vector_coeff, coeff_one]
    by_cases hi : i < h
    · simp [hi, oneCoeffs]
    · have hz : i ≠ 0 := by omega
      simp [hi, hz]
  rw [quotientValue, hone, map_one]

theorem mul_equals_one_iff {h : Nat} (modulus a b : Coefficients h) :
    mulEqualsOne modulus a b = true ↔ multiply modulus a b = oneCoeffs h := by
  simp only [mulEqualsOne, List.all_eq_true, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
    id_eq, decide_eq_true_eq]
  exact ⟨funext, fun h i => congrFun h i⟩

/-- An inverse produced by the coefficient search is an inverse in the
quotient ring. -/
theorem find_inverse_correct {h : Nat} (hh : 0 < h) (modulus a b : Coefficients h)
    (he : findInverse modulus a = some b) : quotientValue modulus a * quotientValue modulus b = 1 := by
  have ht : mulEqualsOne modulus a b = true := List.find?_some he
  have hon := (mul_equals_one_iff modulus a b).mp ht
  calc
    _ = quotientValue modulus (multiply modulus a b) := (quotient_multiply hh modulus a b).symm
    _ = 1 := by rw [hon, quotient_one hh]

/-- Every nonzero residue modulo a binary irreducible polynomial gets an
inverse from the finite executable search. -/
theorem find_inverse_exists {h : Nat} (hh : 0 < h) (modulus a : Coefficients h)
    (hirr : Irreducible (monicCandidate h modulus)) (hne : quotientValue modulus a ≠ 0) :
    ∃ b : Coefficients h, findInverse modulus a = some b ∧ quotientValue modulus a * quotientValue modulus b = 1 := by
  let : Fact (Irreducible (monicCandidate h modulus)) := ⟨hirr⟩
  obtain ⟨b, hb⟩ := (quotient_value_bijective modulus).surjective (quotientValue modulus a)⁻¹
  have hp : multiply modulus a b = oneCoeffs h := by
    apply (quotient_value_bijective modulus).injective
    change AdjoinRoot.mk (monicCandidate h modulus) (polynomialOfVector h (multiply modulus a b)) = _
    rw [quotient_multiply hh, quotient_one hh]
    change quotientValue modulus a * quotientValue modulus b = 1
    rw [hb, mul_inv_cancel₀ hne]
  have hsome : (findInverse modulus a).isSome := by
    rw [findInverse, List.find?_isSome]
    exact ⟨b, coefficient_vectors_complete h b, (mul_equals_one_iff modulus a b).mpr hp⟩
  cases he : findInverse modulus a with
  | none => simp [he] at hsome
  | some b => exact ⟨b, rfl, find_inverse_correct hh modulus a b he⟩

/-- The executable inverse agrees with field inversion, including zero. -/
theorem quotient_inverse {h : Nat} (hh : 0 < h) (modulus a : Coefficients h)
    [hirr : Fact (Irreducible (monicCandidate h modulus))] :
    quotientValue modulus (inverse modulus a) = (quotientValue modulus a)⁻¹ := by
  by_cases hzero : quotientValue modulus a = 0
  · have hnone : findInverse modulus a = none := by
      cases hfind : findInverse modulus a with
      | none => rfl
      | some b =>
        have hone := find_inverse_correct hh modulus a b hfind
        rw [hzero, zero_mul] at hone
        exact (zero_ne_one hone).elim
    rw [inverse, hnone, Option.getD_none, quotient_zero, hzero, inv_zero]
  · obtain ⟨b, hb, hprod⟩ := find_inverse_exists hh modulus a hirr.out hzero
    rw [inverse, hb, Option.getD_some]
    calc
      _ = (quotientValue modulus a)⁻¹ * (quotientValue modulus a * quotientValue modulus b) := by
        rw [← mul_assoc, inv_mul_cancel₀ hzero, one_mul]
      _ = _ := by rw [hprod, mul_one]

end NPOracle.BinaryResidue
