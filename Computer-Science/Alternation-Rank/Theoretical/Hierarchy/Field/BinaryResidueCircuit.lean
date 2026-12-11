import Theoretical.Hierarchy.Field.BinaryResidueCircuitModel
import Theoretical.Hierarchy.Field.BinaryResidueChecker
import Theoretical.Hierarchy.Field.CompiledCoordinateChecker

open scoped BigOperators

namespace NPOracle.BinaryResidue

open BinaryIrreducible LocalArithmetization LocalArithmetization.CoordinateCircuit

private theorem coefficient_bit_eq_true (x : ZMod 2) : coefficientBit x = true ↔ x = 1 := by
  change coefficientCode x = true ↔ x = coefficientCode.symm true
  exact coefficientCode.eq_symm_apply.symm

/-- The quotient representation supplies a bit encoding and the additive
coordinate maps needed by the abstract coordinate compiler. -/
theorem quotient_coordinates_exist {h : Nat} (modulus : Coefficients h) :
    ∃ (e : Coefficients h ≃ Residue modulus) (coordinates : Fin h → Residue modulus →+ ZMod 2),
      (∀ x, e x = quotientValue modulus x) ∧ ∀ x i, coordinates i (e x) = x i := by
  let e := Equiv.ofBijective (quotientValue modulus) (quotient_value_bijective modulus)
  let coords (i : Fin h) : Residue modulus →+ ZMod 2 :=
    { toFun := fun x => e.symm x i
      map_zero' := by
        have he : e (fun _ => 0) = 0 := quotient_zero modulus
        rw [← he, e.symm_apply_apply]
      map_add' := by
        intro x y
        let a := e.symm x
        let b := e.symm y
        have h : e (add a b) = x + y := by
          change quotientValue modulus (add a b) = x + y
          rw [quotient_add]
          change e (e.symm x) + e (e.symm y) = _
          rw [e.apply_symm_apply, e.apply_symm_apply]
        change e.symm (x + y) i = a i + b i
        rw [← h, e.symm_apply_apply]
        rfl }
  exact ⟨e, coords, fun _ => rfl, fun x i => congrFun (e.symm_apply_apply x) i⟩

section Transport

variable {h w gates : Nat} {modulus : Coefficients h} [Fact (Irreducible (monicCandidate h modulus))]
  [DecidableEq (Residue modulus)]

omit [Fact (Irreducible (monicCandidate h modulus))] [DecidableEq (Residue modulus)] in
private theorem equal_codes_iff (x y : Coefficients h) : equalCodes x y = true ↔ x = y := by
  simp only [equalCodes, List.all_eq_true, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
    id_eq, decide_eq_true_eq]
  exact ⟨funext, fun he i => congrFun he i⟩

omit [Fact (Irreducible (monicCandidate h modulus))] in
private theorem decide_equal_codes (e : Coefficients h ≃ Residue modulus) (x y : Coefficients h) :
    equalCodes x y = decide (e x = e y) := by
  apply Bool.eq_iff_iff.mpr
  rw [equal_codes_iff, decide_eq_true_eq, e.apply_eq_iff_eq]

omit [Fact (Irreducible (monicCandidate h modulus))] [DecidableEq (Residue modulus)] in
private theorem code_equals_transport (e : Coefficients h ≃ Residue modulus) (j : Fin (gates + 1))
    (x : Coefficients h) : codeEquals (w := w) (residueCode e) j (e x) = codeEquals (vectorCode h) j x := by
  simp [codeEquals, residueCode]

private theorem input_equals_transport (hh : 0 < h) (e : Coefficients h ≃ Residue modulus)
    (hmap : ∀ x, e x = quotientValue modulus x) (history : List (Coefficients h)) (i : Nat) (x : Coefficients h) :
    inputEquals (w := w) (gates := gates) (h := h) (history.map e) i (e x) =
      residueInputEquals history i x := by
  have hzero : e (fun _ => 0) = 0 := (hmap _).trans (quotient_zero modulus)
  have hone : e (oneCoeffs h) = 1 := (hmap _).trans (quotient_one hh modulus)
  simp only [inputEquals, residueInputEquals, List.getElem?_map, List.length_map]
  cases history[i]? with
  | some a => simp only [Option.map_some, decide_equal_codes e]
  | none =>
    simp only [Option.map_none, decide_equal_codes e, hzero, hone, decide_eq_true_eq]

private theorem row_term_transport (hh : 0 < h) (e : Coefficients h ≃ Residue modulus)
    (hmap : ∀ x, e x = quotientValue modulus x) (history : List (Coefficients h))
    (c : Constraint) (j : Fin gates) (prev : Coefficients h) (args : Fin c.arity → Coefficients h) :
    rowTerm (w := w) (residueCode e) (history.map e) c j (e prev) (fun i => e (args i)) =
      residueRowTerm modulus history c j prev args := by
  have hprod : e (multiply modulus prev (localValueCode modulus c.valid args)) =
      e prev * localExtension c.valid (fun i => e (args i)) := by
    simp only [hmap]
    have hmul : quotientValue modulus (multiply modulus prev (localValueCode modulus c.valid args)) =
        quotientValue modulus prev * quotientValue modulus (localValueCode modulus c.valid args) := quotient_multiply hh modulus _ _
    rw [hmul, quotient_local_value hh]
  rw [rowTerm, residueRowTerm, ← hprod]
  simp only [input_equals_transport hh e hmap, code_equals_transport]

private theorem tuples_map {A B : Type} (map : A → B) (xs : List A) (n : Nat) :
    tuples (xs.map map) n = (tuples xs n).map (fun v i => map (v i)) := by
  induction n with
  | zero =>
    rw [tuples, tuples, List.map_singleton]
    exact congrArg (fun v => [v]) (funext fun i => i.elim0)
  | succ n ih =>
    rw [tuples, tuples, List.flatMap_map, List.map_flatMap, ih]
    apply List.flatMap_congr
    intro x _
    simp only [List.map_map]
    apply List.map_congr_left
    intro v _
    exact funext (Fin.cases rfl (fun _ => rfl))

private theorem row_formula_transport (hh : 0 < h) (e : Coefficients h ≃ Residue modulus)
    (hmap : ∀ x, e x = quotientValue modulus x) (history : List (Coefficients h)) (c : Constraint) (j : Fin gates) :
    rowFormula (w := w) ((coefficientVectors h).map e) (residueCode e) (history.map e) c j =
      residueRowFormula modulus history c j := by
  simp only [rowFormula, residueRowFormula, List.flatMap_map, tuples_map, List.map_map]
  congr 1
  apply List.flatMap_congr
  intro previous _
  apply List.map_congr_left
  intro args _
  exact row_term_transport hh e hmap history c j previous args

omit [DecidableEq (Residue modulus)] in
private theorem output_formula_transport (e : Coefficients h ≃ Residue modulus)
    (coord : Residue modulus →+ ZMod 2) (i : Fin h) (hspec : ∀ x, coord (e x) = x i) :
    outputFormula (w := w) (gates := gates) ((coefficientVectors h).map e) (residueCode e) coord =
      residueOutputFormula i := by
  simp only [outputFormula, residueOutputFormula, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply, hspec, code_equals_transport, coefficient_bit_eq_true]

/-- The executable binary compiler produces precisely the same ordinary
Boolean circuit as the abstract compiler over the quotient field. -/
theorem compile_residue_eq (hh : 0 < h) (e : Coefficients h ≃ Residue modulus)
    (hmap : ∀ x, e x = quotientValue modulus x) (coord : Residue modulus →+ ZMod 2)
    (i : Fin h) (hspec : ∀ x, coord (e x) = x i) (cs : List Constraint) (history : List (Coefficients h)) :
    compileResidue w modulus i cs history =
      compiledCircuit w ((coefficientVectors h).map e) (residueCode e) coord cs (history.map e) := by
  have hone : e (oneCoeffs h) = 1 := (hmap _).trans (quotient_one hh modulus)
  have hinput : codeEquals (w := w) (residueCode e) (0 : Fin (cs.length + 1)) (1 : Residue modulus) =
      codeEquals (vectorCode h) 0 (oneCoeffs h) := by
    rw [← hone, code_equals_transport]
  simp only [compileResidue, compiledCircuit, compile, hinput, row_formula_transport hh e hmap,
    output_formula_transport e coord i hspec]

/-- The executable query preserves the exact number of satisfying
assignments, including the unique product-register completion. -/
theorem compile_residue_accepting_count (hh : 0 < h) (e : Coefficients h ≃ Residue modulus)
    (hmap : ∀ x, e x = quotientValue modulus x) (coord : Residue modulus →+ ZMod 2)
    (i : Fin h) (hspec : ∀ x, coord (e x) = x i) (cs : List Constraint) (history : List (Coefficients h)) :
    (∑ v : Wire w cs.length h → Bool, indicator ((compileResidue w modulus i cs history).eval v = true) 1) =
      coordinateTailCount coord cs (history.map e) w := by
  rw [compile_residue_eq hh e hmap coord i hspec]
  apply compiled_coordinate_accepting_count
  intro x
  exact List.mem_map.mpr ⟨e.symm x, coefficient_vectors_complete h _, e.apply_symm_apply x⟩

/-- A correct parity oracle queried through the executable compiler yields
the true sum-check sample, reconstructed in the encoded field. -/
theorem query_residue_sample_correct (hh : 0 < h) (e : Coefficients h ≃ Residue modulus)
    (hmap : ∀ x, e x = quotientValue modulus x) (coordinates : Fin h → Residue modulus →+ ZMod 2)
    (hspec : ∀ x i, coordinates i (e x) = x i) (cs : List Constraint) (candidate : ParityCircuitOracle)
    (honest : ∀ n (C : BooleanCircuit n), candidate n C =
      (((∑ v : Fin n → Bool, indicator (C.eval v = true) 1) % 2) == 1))
    (history : List (Coefficients h)) (remaining : Nat) (point : Coefficients h) :
    e (queryResidueSample modulus cs candidate history remaining point) =
      SumCheck.partialSum (traceValue cs) ((history ++ [point]).map e) remaining := by
  let trueSample := SumCheck.partialSum (traceValue cs) ((history ++ [point]).map e) remaining
  apply e.symm.injective
  rw [e.symm_apply_apply]
  funext i
  change bit (R := ZMod 2) (candidate _ (compileResidue remaining modulus i cs (history ++ [point]))) =
    e.symm trueSample i
  have hcoord : coordinates i trueSample = e.symm trueSample i :=
    (congrArg (coordinates i) (e.apply_symm_apply trueSample).symm).trans (hspec _ i)
  rw [honest, compile_residue_accepting_count hh e hmap (coordinates i) i (fun x => hspec x i)]
  exact (coordinate_tail_is_parity (coordinates i) cs ((history ++ [point]).map e) remaining).symm.trans hcoord

/-- The actual Boolean circuit generated from residues satisfies the
existing node bound after substituting the binary field's exact size. -/
theorem compile_residue_circuit_size (hh : 0 < h) (e : Coefficients h ≃ Residue modulus)
    (hmap : ∀ x, e x = quotientValue modulus x) (coord : Residue modulus →+ ZMod 2)
    (i : Fin h) (hspec : ∀ x, coord (e x) = x i) (cs : List Constraint)
    (hlocal : ∀ c ∈ cs, c.arity ≤ 3) (history : List (Coefficients h)) :
    (compileResidue w modulus i cs history).formulaNodes ≤
      5 + 2 * h + cs.length * (1 + (2 ^ h) ^ 4 * (11 + 4 * h)) + (2 ^ h) * (1 + 2 * h) := by
  rw [compile_residue_eq hh e hmap coord i hspec]
  have hcard : (coefficientVectors h).length = 2 ^ h := by
    simpa only [candidates, List.length_map] using candidates_length h
  have hfield : 0 < ((coefficientVectors h).map e).length := by rw [List.length_map, hcard]; positivity
  simpa only [List.length_map, hcard] using compiled_coordinate_circuit_size
    ((coefficientVectors h).map e) hfield (residueCode e) coord cs hlocal (history.map e) w

end Transport

end NPOracle.BinaryResidue
