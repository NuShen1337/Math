import Theoretical.Hierarchy.Field.BinaryIrreducibleModel
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.PrimitiveElement

open scoped Polynomial
open Polynomial

namespace NPOracle.BinaryIrreducible

private theorem zmod_two_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hv := ZMod.val_lt x
  have he := ZMod.natCast_zmod_val x
  have h : x.val = 0 ∨ x.val = 1 := by omega
  rcases h with h | h
  · exact Or.inl (by simpa [h] using he.symm)
  · exact Or.inr (by simpa [h] using he.symm)

theorem coefficient_vectors_complete (n : Nat) (v : Fin n → ZMod 2) : v ∈ coefficientVectors n := by
  induction n with
  | zero => exact List.mem_singleton.mpr (funext fun i => i.elim0)
  | succ n ih =>
    have hv := ih (fun i => v i.succ)
    have he : Fin.cons (v 0) (fun i => v i.succ) = v := by
      ext i
      exact Fin.cases rfl (fun _ => rfl) i
    rw [coefficientVectors, List.mem_append]
    rcases zmod_two_cases (v 0) with h | h
    · exact Or.inl (List.mem_map.mpr ⟨_, hv, h ▸ he⟩)
    · exact Or.inr (List.mem_map.mpr ⟨_, hv, h ▸ he⟩)

theorem candidates_length (n : Nat) : (candidates n).length = 2 ^ n := by
  have h (k : Nat) : (coefficientVectors k).length = 2 ^ k := by
    induction k with
    | zero => rfl
    | succ k ih => simp [coefficientVectors, ih, pow_succ, Nat.mul_two]
  simp [candidates, h]

/-- Each possible positive split of the degree gives exactly `2^n`
ordered factor pairs. -/
theorem candidate_products_length (n : Nat) : (candidateProducts n).length = (n - 1) * 2 ^ n := by
  rw [candidateProducts, List.length_flatMap]
  have h (i : Nat) (hi : i ∈ List.range (n - 1)) :
      ((candidates (i + 1)).flatMap (fun f => (candidates (n - (i + 1))).map (fun g => f * g))).length =
        2 ^ n := by
    rw [List.length_flatMap]
    simp only [List.length_map, candidates_length, List.map_const', List.sum_replicate_nat, ← pow_add]
    congr 1
    have hi' := List.mem_range.mp hi
    omega
  rw [List.map_congr_left h]
  simp

theorem polynomial_of_vector_coeff (n : Nat) (v : Fin n → ZMod 2) (k : Nat) :
    (polynomialOfVector n v).coeff k = if hk : k < n then v ⟨k, hk⟩ else 0 := by
  induction n generalizing k with
  | zero => simp [polynomialOfVector]
  | succ n ih =>
    cases k with
    | zero => simp [polynomialOfVector]
    | succ k => simp [polynomialOfVector, coeff_add, coeff_X_mul, ih]

theorem polynomial_of_vector_degree (n : Nat) (v : Fin n → ZMod 2) :
    (polynomialOfVector n v).degree < n := by
  rw [degree_lt_iff_coeff_zero]
  intro k hk
  simp [polynomial_of_vector_coeff, Nat.not_lt.mpr hk]

theorem monic_candidate (n : Nat) (v : Fin n → ZMod 2) : (monicCandidate n v).Monic :=
  (monic_X_pow n).add_of_left (by rw [degree_X_pow]; exact polynomial_of_vector_degree n v)

theorem candidate_nat_degree (n : Nat) (v : Fin n → ZMod 2) : (monicCandidate n v).natDegree = n := by
  have hd : (polynomialOfVector n v).degree < (X ^ n : (ZMod 2)[X]).degree := by
    rw [degree_X_pow]
    exact polynomial_of_vector_degree n v
  unfold monicCandidate
  rw [natDegree_add_eq_left_of_degree_lt hd, natDegree_X_pow]

private theorem candidate_of_monic {p : (ZMod 2)[X]} (hp : p.Monic) :
    monicCandidate p.natDegree (fun i => p.coeff i) = p := by
  ext k
  rw [monicCandidate, coeff_add, coeff_X_pow, polynomial_of_vector_coeff]
  by_cases h : k < p.natDegree
  · simp [h, h.ne]
  by_cases he : k = p.natDegree
  · subst k
    simp [coeff_natDegree, hp.leadingCoeff]
  · have hgt : p.natDegree < k := by omega
    simp [h, he, coeff_eq_zero_of_natDegree_lt hgt]

theorem mem_candidates_iff (n : Nat) (p : (ZMod 2)[X]) :
    p ∈ candidates n ↔ p.Monic ∧ p.natDegree = n := by
  constructor
  · intro h
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp h
    exact ⟨monic_candidate n v, candidate_nat_degree n v⟩
  · rintro ⟨hp, rfl⟩
    exact List.mem_map.mpr ⟨_, coefficient_vectors_complete _ _, candidate_of_monic hp⟩

private theorem mem_products_iff (n : Nat) (p : (ZMod 2)[X]) : p ∈ candidateProducts n ↔
    ∃ f g : (ZMod 2)[X], f.Monic ∧ g.Monic ∧ 0 < f.natDegree ∧ 0 < g.natDegree ∧
      f.natDegree + g.natDegree = n ∧ f * g = p := by
  constructor
  · intro h
    obtain ⟨i, hi, hb⟩ := List.mem_flatMap.mp h
    obtain ⟨f, hf, hc⟩ := List.mem_flatMap.mp hb
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
    rw [List.mem_range] at hi
    obtain ⟨hmf, hfd⟩ := (mem_candidates_iff _ _).mp hf
    obtain ⟨hmg, hgd⟩ := (mem_candidates_iff _ _).mp hg
    exact ⟨f, g, hmf, hmg, by omega, by omega, by omega, rfl⟩
  · rintro ⟨f, g, hmf, hmg, hfp, hgp, hn, rfl⟩
    refine List.mem_flatMap.mpr ⟨f.natDegree - 1, List.mem_range.mpr (by omega), ?_⟩
    refine List.mem_flatMap.mpr ⟨f, (mem_candidates_iff _ _).mpr ⟨hmf, by omega⟩, ?_⟩
    exact List.mem_map.mpr ⟨g, (mem_candidates_iff _ _).mpr ⟨hmg, by omega⟩, rfl⟩

private theorem candidate_test {n : Nat} {p : (ZMod 2)[X]} (hn : 0 < n)
    (hp : p.Monic) (hd : p.natDegree = n) :
    (candidateProducts n).all (fun product => decide (product ≠ p)) = true ↔ Irreducible p := by
  have h1 : p ≠ 1 := by intro he; rw [he, natDegree_one] at hd; omega
  rw [List.all_eq_true, hp.irreducible_iff_natDegree, and_iff_right h1]
  simp only [decide_eq_true_eq]
  constructor
  · intro h f g hmf hmg hfg
    by_contra! hpos
    have hdegree : f.natDegree + g.natDegree = n := by rwa [← hmf.natDegree_mul hmg, hfg]
    exact h p ((mem_products_iff n p).mpr ⟨f, g, hmf, hmg, by omega, by omega, hdegree, hfg⟩) rfl
  · intro h product hmem hsame
    subst product
    obtain ⟨f, g, hmf, hmg, hfp, hgp, _, he⟩ := (mem_products_iff n p).mp hmem
    exact (h f g hmf hmg he).elim hfp.ne' hgp.ne'

theorem monic_irreducible_exists (n : Nat) (hn : 0 < n) :
    ∃ p : (ZMod 2)[X], p.Monic ∧ p.natDegree = n ∧ Irreducible p := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := GaloisField 2 n
  obtain ⟨x, hx⟩ := Field.exists_primitive_element_of_finite_top (ZMod 2) K
  have hi : IsIntegral (ZMod 2) x := IsIntegral.of_finite _ _
  have hd := (Field.primitive_element_iff_minpoly_natDegree_eq (ZMod 2) x).mp hx
  exact ⟨minpoly (ZMod 2) x, minpoly.monic hi, hd.trans (GaloisField.finrank 2 hn.ne'), minpoly.irreducible hi⟩

theorem encoded_coeff_correct {n : Nat} (v : Fin n → ZMod 2) (k : Nat) :
    encodedCoeff v k = (monicCandidate n v).coeff k := by
  rw [monicCandidate, coeff_add, coeff_X_pow, polynomial_of_vector_coeff]
  by_cases hk : k < n
  · simp [encodedCoeff, hk, hk.ne]
  by_cases he : k = n
  · simp [encodedCoeff, he]
  · simp [encodedCoeff, hk, he]

private theorem convolution_coeff_correct {n m : Nat} (v : Fin n → ZMod 2) (w : Fin m → ZMod 2) (k : Nat) :
    convolutionCoeff v w k = (monicCandidate n v * monicCandidate m w).coeff k := by
  rw [convolutionCoeff, List.sum_ofFn, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      (monicCandidate n v).coeff i * (monicCandidate m w).coeff j) k, Finset.sum_range]
  simp only [encoded_coeff_correct]

private theorem matches_product_correct {n : Nat} (i : Nat) (hi : i < n - 1)
    (v : Fin n → ZMod 2) (a : Fin (i + 1) → ZMod 2) (b : Fin (n - (i + 1)) → ZMod 2) :
    matchesProduct v a b = true ↔ monicCandidate (i + 1) a * monicCandidate (n - (i + 1)) b = monicCandidate n v := by
  rw [matchesProduct, List.all_eq_true]
  simp only [decide_eq_true_eq, List.mem_range, convolution_coeff_correct, encoded_coeff_correct]
  constructor
  · intro h
    ext k
    by_cases hk : k < n + 1
    · exact h k hk
    · have hdeg : (monicCandidate (i + 1) a * monicCandidate (n - (i + 1)) b).natDegree = n := by
        rw [(monic_candidate _ _).natDegree_mul (monic_candidate _ _), candidate_nat_degree, candidate_nat_degree]
        omega
      rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt]
      rw [candidate_nat_degree]
      omega
  · intro he k _
    rw [he]

private theorem passes_factor_test_iff {n : Nat} (hn : 0 < n) (v : Fin n → ZMod 2) :
    passesFactorTest v = true ↔ Irreducible (monicCandidate n v) := by
  rw [← candidate_test hn (monic_candidate n v) (candidate_nat_degree n v), List.all_eq_true]
  simp only [passesFactorTest, List.all_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    decide_eq_true_eq, candidateProducts, List.mem_flatMap, candidates, List.mem_map, List.mem_range]
  constructor
  · intro h p hp
    obtain ⟨i, hi, f, ⟨a, ha, rfl⟩, g, ⟨b, hb, rfl⟩, rfl⟩ := hp
    exact fun he => h i hi a ha b hb ((matches_product_correct i hi v a b).mpr he)
  · intro h i hi a ha b hb he
    have hp := (matches_product_correct i hi v a b).mp he
    exact h _ ⟨i, hi, _, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩ hp

/-- Every positive-width execution returns a monic irreducible polynomial
of the requested width. -/
theorem find_monic_irreducible_spec (n : Nat) (hn : 0 < n) :
    ∃ v : Fin n → ZMod 2, findMonicIrreducible n = some v ∧ (monicCandidate n v).Monic ∧
      (monicCandidate n v).natDegree = n ∧ Irreducible (monicCandidate n v) := by
  obtain ⟨p, hm, hd, hi⟩ := monic_irreducible_exists n hn
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ((mem_candidates_iff n p).mpr ⟨hm, hd⟩)
  have h : (findMonicIrreducible n).isSome := by
    rw [findMonicIrreducible, ite_eq_right hn.ne', List.find?_isSome]
    exact ⟨v, hv, (passes_factor_test_iff hn v).mpr hi⟩
  cases he : findMonicIrreducible n with
  | none => simp [he] at h
  | some result =>
    have hfind : (coefficientVectors n).find? passesFactorTest = some result := by
      simpa [findMonicIrreducible, hn.ne'] using he
    exact ⟨result, rfl, monic_candidate n result, candidate_nat_degree n result,
      (passes_factor_test_iff hn result).mp (List.find?_some hfind)⟩

end NPOracle.BinaryIrreducible
