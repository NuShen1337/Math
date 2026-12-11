import Theoretical.Hierarchy.Field.ResidueUniformMultiply

namespace NPOracle.BinaryResidue.Uniform

open BinaryIrreducible BitEmit

variable {A : Type} {s : A → List Bool} {n k : A → Nat}
  {p x y v q : ∀ a, Coefficients (n a)}

theorem one_writer (hn : Counts s n) : Writes s (fun a => coeffs (oneCoeffs (n a))) := by
  apply Writes.digits hn
  refine ((Counts.column s n).equal (Counts.constant _ 0)).same fun z => ?_
  change _ = coefficientCode (if z.2.val = 0 then 1 else 0)
  by_cases h : z.2.val = 0 <;> simp [h] <;> rfl

theorem zero_writer (hn : Counts s n) :
    Writes s (fun a => coeffs (fun _ : Fin (n a) => 0)) :=
  Writes.digits hn (fun _ _ => false) (Tests.fixed _ false)

theorem subtract_writer (hn : Counts s n)
    (hx : Writes s (fun a => coeffs (x a))) (hy : Writes s (fun a => coeffs (y a))) :
    Writes s (fun a => coeffs (subtract (x a) (y a))) := by
  refine (add_writer hn hx hy).eq fun a => congrArg coeffs ?_
  funext i
  exact (by decide : ∀ x y : ZMod 2, x+y = x-y) _ _

theorem equal_writer (hn : Counts s n)
    (hx : Writes s (fun a => coeffs (x a))) (hy : Writes s (fun a => coeffs (y a))) :
    Tests s (fun a => equalCodes (x a) (y a)) := by
  have i := Counts.column s n
  have b := read_low (hx.row n) i
  have c := read_low (hy.row n) i
  have test : Tests (rowInput s n) (fun z => decide (x z.1 z.2 = y z.1 z.2)) := by
    refine (b.xor c).not.same fun z => ?_
    simp only [lowerCoeff,dite_eq_left z.2.isLt]
    exact (by decide : ∀ x y : ZMod 2, (!Bool.xor (coefficientCode x) (coefficientCode y)) =
      decide (x=y)) _ _
  refine (Tests.every hn (fun a i => decide (x a i = y a i)) test).same fun a => ?_
  apply Bool.eq_iff_iff.mpr
  simp only [equalCodes,List.all_eq_true,List.mem_ofFn,forall_exists_index,
    forall_apply_eq_imp_iff,id_eq,decide_eq_true_eq]

/-- For nonunits the search yields no row. In that case the machine
outputs a full zero vector as required by the inverse convention. -/
theorem inverse_writer (hn : Counts s n) (size : Counts s (fun a => 2^n a)) (pos : ∀ a, 0 < n a)
    (hp : Writes s (fun a => coeffs (p a))) (hx : Writes s (fun a => coeffs (x a))) :
    Writes s (fun a => coeffs (inverse (p a) (x a))) := by
  let r := fun a => 2^n a
  have y := entry_writer (hn.row r) (size.row r) (Counts.column s r)
  have prod := multiply_writer (hn.row r) (size.row r) (fun z => pos z.1) (hp.row r) (hx.row r) y
  have ok := equal_writer (hn.row r) prod (one_writer (hn.row r))
  have f := find_first hn size (fun a => mulEqualsOne (p a) (x a)) ok
  refine (Writes.branch (f.length.equal (Counts.constant _ 0)) (zero_writer hn) f).eq fun a => ?_
  unfold inverse findInverse
  cases e : (coefficientVectors (n a)).find? (mulEqualsOne (p a) (x a)) with
  | none => simp
  | some v => simp [coeffs,(pos a).ne']

end NPOracle.BinaryResidue.Uniform
