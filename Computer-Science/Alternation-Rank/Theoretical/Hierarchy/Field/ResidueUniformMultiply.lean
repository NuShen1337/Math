import Theoretical.Hierarchy.Field.ResidueUniformDivision

namespace NPOracle.BinaryResidue.Uniform

open BinaryIrreducible BitEmit

variable {A : Type} {s : A → List Bool} {n k : A → Nat}
  {p x y v q : ∀ a, Coefficients (n a)}

theorem mixed_writer (hn : Counts s n)
    (hp : Writes s (fun a => coeffs (p a))) (hq : Writes s (fun a => coeffs (q a)))
    (hk : Counts s k) :
    Tests s (fun a => coefficientCode (mixed (p a) (q a) (k a))) := by
  let r := fun a => k a+1
  have i := Counts.column s r
  have j := (hk.row r).sub i
  exact sum_writer (hk.add (Counts.constant _ 1))
    (fun a l => encodedCoeff (p a) l * lowerCoeff (q a) (k a - l.val))
    (times (read_monic (hn.row r) (hp.row r) i) (read_low (hq.row r) j))

theorem identity_writer (hn : Counts s n)
    (hp : Writes s (fun a => coeffs (p a))) (hx : Writes s (fun a => coeffs (x a)))
    (hy : Writes s (fun a => coeffs (y a))) (hv : Writes s (fun a => coeffs (v a)))
    (hq : Writes s (fun a => coeffs (q a))) :
    Tests s (fun a => identityTest (p a) (x a) (y a) (v a) (q a)) := by
  let r := fun a => 2*n a
  have k := Counts.column s r
  have b := plus (read_low (hv.row r) k) (mixed_writer (hn.row r) (hp.row r) (hq.row r) k)
  have c := product (hx.row r) (hy.row r) k
  apply all_range ((Counts.constant _ 2).mul hn)
  refine (b.xor c).not.same fun z => ?_
  exact (by decide : ∀ x y : ZMod 2, (!Bool.xor (coefficientCode x) (coefficientCode y)) =
    decide (x=y)) _ _

theorem remainder_writer (hn : Counts s n) (size : Counts s (fun a => 2^n a))
    (hp : Writes s (fun a => coeffs (p a))) (hx : Writes s (fun a => coeffs (x a)))
    (hy : Writes s (fun a => coeffs (y a))) (hv : Writes s (fun a => coeffs (v a))) :
    Tests s (fun a => remainderTest (p a) (x a) (y a) (v a)) := by
  let r := fun a => 2^n a
  have q := entry_writer (hn.row r) (size.row r) (Counts.column s r)
  have check := identity_writer (hn.row r) (hp.row r) (hx.row r) (hy.row r) (hv.row r) q
  exact (all_coeffs size (fun a b => !(identityTest (p a) (x a) (y a) (v a) b)) check.not).not

private theorem found {h : Nat} (pos : 0 < h) (modulus a b : Coefficients h) :
    (coefficientVectors h).find? (remainderTest modulus a b) = some (multiply modulus a b) := by
  cases e : (coefficientVectors h).find? (remainderTest modulus a b) with
  | none =>
    exact False.elim (List.find?_eq_none.mp e _ (coefficient_vectors_complete h (multiply modulus a b))
      ((remainder_iff pos _ _ _ _).mpr rfl))
  | some v =>
    exact congrArg some ((remainder_iff pos _ _ _ _).mp (List.find?_some e))

/-- Search for a quotient and a remainder of degree below the modulus
degree. Division uniqueness identifies the result with the descending
cancellation algorithm in the original field implementation. -/
theorem multiply_writer (hn : Counts s n) (size : Counts s (fun a => 2^n a)) (pos : ∀ a, 0 < n a)
    (hp : Writes s (fun a => coeffs (p a))) (hx : Writes s (fun a => coeffs (x a)))
    (hy : Writes s (fun a => coeffs (y a))) :
    Writes s (fun a => coeffs (multiply (p a) (x a) (y a))) := by
  let r := fun a => 2^n a
  have v := entry_writer (hn.row r) (size.row r) (Counts.column s r)
  have test := remainder_writer (hn.row r) (size.row r) (hp.row r) (hx.row r) (hy.row r) v
  refine (find_first hn size (fun a => remainderTest (p a) (x a) (y a)) test).eq fun a => ?_
  rw [found (pos a)]
  rfl

end NPOracle.BinaryResidue.Uniform
