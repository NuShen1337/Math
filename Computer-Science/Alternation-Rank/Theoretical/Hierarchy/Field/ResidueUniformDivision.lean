import Theoretical.Hierarchy.Field.ResidueUniformField

namespace NPOracle.BinaryResidue.Uniform

open BinaryIrreducible BitEmit

open Polynomial
open scoped Polynomial

variable {h : Nat}

def mixed (modulus q : Coefficients h) (k : Nat) : ZMod 2 :=
  (List.ofFn (fun i : Fin (k+1) => encodedCoeff modulus i.val * lowerCoeff q (k-i.val))).sum

def identityTest (modulus a b r q : Coefficients h) : Bool :=
  (List.range (2*h)).all fun k =>
    decide (lowerCoeff r k + mixed modulus q k = productCoeff a b k)

def remainderTest (modulus a b r : Coefficients h) : Bool :=
  !((coefficientVectors h).all fun q => !(identityTest modulus a b r q))

private theorem mixed_eq (modulus q : Coefficients h) (k : Nat) :
    mixed modulus q k = (monicCandidate h modulus * polynomialOfVector h q).coeff k := by
  rw [mixed,List.sum_ofFn,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (monicCandidate h modulus).coeff i * (polynomialOfVector h q).coeff j) k,
    Finset.sum_range]
  simp only [encoded_coeff_correct,polynomial_of_vector_coeff,lowerCoeff]

private theorem product_eq (a b : Coefficients h) (k : Nat) :
    productCoeff a b k = (polynomialOfVector h a * polynomialOfVector h b).coeff k := by
  rw [productCoeff,List.sum_ofFn,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (polynomialOfVector h a).coeff i * (polynomialOfVector h b).coeff j) k,
    Finset.sum_range]
  simp only [polynomial_of_vector_coeff,lowerCoeff]

private theorem small (pos : 0 < h) (a : Coefficients h) : (polynomialOfVector h a).natDegree < h := by
  by_cases e : polynomialOfVector h a = 0
  · simp [e,pos]
  exact (natDegree_lt_iff_degree_lt e).mpr (polynomial_of_vector_degree h a)

private theorem identity_iff (pos : 0 < h) (modulus a b r q : Coefficients h) :
    identityTest modulus a b r q = true ↔
      polynomialOfVector h r + monicCandidate h modulus * polynomialOfVector h q =
        polynomialOfVector h a * polynomialOfVector h b := by
  simp only [identityTest,List.all_eq_true,List.mem_range,decide_eq_true_eq,mixed_eq,product_eq]
  constructor
  · intro good
    ext k
    rw [coeff_add]
    by_cases hk : k < 2*h
    · rw [polynomial_of_vector_coeff]
      exact good k hk
    have e := natDegree_mul_le (p := monicCandidate h modulus) (q := polynomialOfVector h q)
    have f := natDegree_mul_le (p := polynomialOfVector h a) (q := polynomialOfVector h b)
    rw [candidate_nat_degree] at e
    have hr := small pos r
    have hq := small pos q
    have ha := small pos a
    have hb := small pos b
    rw [coeff_eq_zero_of_natDegree_lt (hr.trans_le (by omega)),
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt e (by omega)),
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt f (by omega)),zero_add]
  · intro he k _
    rw [← he,coeff_add,polynomial_of_vector_coeff]
    rfl

private theorem encode_short (p : (ZMod 2)[X]) (hp : p.natDegree < h) :
    polynomialOfVector h (fun i => p.coeff i.val) = p := by
  ext k
  rw [polynomial_of_vector_coeff]
  by_cases hk : k < h
  · rw [dite_eq_left hk]
  · rw [dite_eq_right hk,coeff_eq_zero_of_natDegree_lt (hp.trans_le (by omega))]

theorem remainder_iff (pos : 0 < h) (modulus a b r : Coefficients h) :
    remainderTest modulus a b r = true ↔ r = multiply modulus a b := by
  let p := polynomialOfVector h a * polynomialOfVector h b
  let f := monicCandidate h modulus
  have mon : f.Monic := monic_candidate _ _
  have deg : (polynomialOfVector h r).degree < f.degree := by
    rw [degree_eq_natDegree mon.ne_zero,show f.natDegree = h from candidate_nat_degree _ _]
    exact polynomial_of_vector_degree h r
  have spec : remainderTest modulus a b r = true ↔
      ∃ q : Coefficients h, polynomialOfVector h r + f * polynomialOfVector h q = p := by
    have negate (b : Bool) : (¬ b = false) ↔ b = true := by cases b <;> decide
    simp only [p,f,remainderTest,Bool.not_eq_true',List.all_eq_false,
      negate,identity_iff pos,coefficient_vectors_complete,true_and]
  rw [spec]
  constructor
  · rintro ⟨q,hq⟩
    have e := (div_modByMonic_unique (polynomialOfVector h q) _ mon ⟨hq,deg⟩).2
    have eq : polynomialOfVector h (multiply modulus a b) = polynomialOfVector h r :=
      (evaluate_multiply_remainder pos modulus a b).trans e
    funext i
    have hi := congrArg (fun g : (ZMod 2)[X] => g.coeff i.val) eq
    simpa [polynomial_of_vector_coeff] using hi.symm
  · rintro rfl
    have fit : (p /ₘ f).natDegree < h := by
      rw [natDegree_divByMonic _ mon,show f.natDegree = h from candidate_nat_degree _ _]
      have hm : p.natDegree ≤ (polynomialOfVector h a).natDegree +
          (polynomialOfVector h b).natDegree := natDegree_mul_le
      have ha := small pos a
      have hb := small pos b
      omega
    refine ⟨fun i => (p /ₘ f).coeff i.val,?_⟩
    rw [encode_short _ fit,evaluate_multiply_remainder pos]
    exact modByMonic_add_div p f

end NPOracle.BinaryResidue.Uniform
