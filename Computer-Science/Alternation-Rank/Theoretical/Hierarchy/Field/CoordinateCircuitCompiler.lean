import Theoretical.Hierarchy.Field.CoordinateCircuitCompilerModel
import Theoretical.Hierarchy.Field.CoordinateSumCheck
import Theoretical.Machines.Circuits.BooleanCircuit
import Theoretical.Machines.Circuits.UnboundedFormula

open scoped BigOperators

namespace NPOracle.LocalArithmetization.CoordinateCircuit

variable {F : Type} [Field F] [DecidableEq F] {w gates h : Nat}

omit [Field F] [DecidableEq F] in
private theorem tuples_complete (field : List F) (hfield : ∀ x, x ∈ field) {n : Nat} (xs : Fin n → F) :
    xs ∈ tuples field n := by
  induction n with
  | zero =>
    exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ n ih =>
    apply List.mem_flatMap.mpr
    refine ⟨xs 0, hfield _, List.mem_map.mpr ⟨fun i : Fin n => xs i.succ, ih _, ?_⟩⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

private theorem any_list_spec {I : Type} (fs : List (UnboundedFormula I)) (v : I → Bool) :
    (anyList fs).eval v = true ↔ ∃ f ∈ fs, f.eval v = true := by
  rw [anyList, UnboundedFormula.eval_any]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨fs[i.val], List.getElem_mem i.isLt, hi⟩
  · rintro ⟨f, hf, he⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
    exact ⟨⟨i, hi⟩, he⟩

omit [Field F] [DecidableEq F] in
private theorem code_equals_spec (code : F ≃ (Fin h → Bool)) (v : Wire w gates h → Bool)
    (j : Fin (gates + 1)) (x : F) :
    (codeEquals code j x).eval v = true ↔ productValue code v j = x := by
  rw [codeEquals, UnboundedFormula.eval_all, ← code.apply_eq_iff_eq]
  change (∀ i, (if code x i then UnboundedFormula.input (productWire j i) else
    (UnboundedFormula.input (productWire j i)).neg).eval v = true) ↔
    code (code.symm (fun i => v (productWire j i))) = code x
  rw [Equiv.apply_symm_apply, funext_iff]
  apply forall_congr'
  intro i
  cases code x i <;> cases hv : v (productWire j i) <;> simp [hv]

private theorem input_equals_spec (history : List F) (v : Wire w gates h → Bool) (i : Nat) (x : F) :
    (inputEquals history i x).eval v = true ↔ (history ++ witnessValues v)[i]?.getD 0 = x := by
  cases ha : history[i]? with
  | some a =>
    have hi := (List.getElem?_eq_some_iff.mp ha).choose
    simp [inputEquals, ha, List.getElem?_append_left hi]
  | none =>
    have hi := List.getElem?_eq_none_iff.mp ha
    by_cases hj : i - history.length < w
    · let j : Fin w := ⟨i - history.length, hj⟩
      have he : (history ++ witnessValues v)[i]?.getD 0 = bit (v (witnessWire j)) := by
        rw [List.getElem?_append_right hi]
        simp [witnessValues, hj, j]
      rw [he]
      change (inputEquals history i x).eval v = true ↔ bit (v (witnessWire j)) = x
      simp only [inputEquals, ha, dite_eq_left hj]
      change (if x = 0 then (UnboundedFormula.input (witnessWire j)).neg
        else if x = 1 then UnboundedFormula.input (witnessWire j)
        else UnboundedFormula.literal false).eval v = true ↔ bit (v (witnessWire j)) = x
      by_cases hx : x = 0
      · subst x
        cases hb : v (witnessWire j) <;> simp [bit, hb]
      · by_cases hy : x = 1
        · subst x
          cases hb : v (witnessWire j) <;> simp [bit, hb]
        · cases v (witnessWire j) <;> simp [bit, hx, hy, Ne.symm hx, Ne.symm hy]
    · have he : (history ++ witnessValues v)[i]?.getD 0 = 0 := by
        rw [List.getElem?_append_right hi]
        simp [witnessValues, hj]
      simp [inputEquals, ha, hj, he]

private theorem row_formula_spec (field : List F) (hfield : ∀ x, x ∈ field)
    (code : F ≃ (Fin h → Bool)) (history : List F) (v : Wire w gates h → Bool)
    (c : Constraint) (j : Fin gates) :
    (rowFormula field code history c j).eval v = true ↔
      productValue code v j.succ =
        productValue code v j.castSucc * gateValue c (history ++ witnessValues v) := by
  unfold rowFormula
  rw [any_list_spec]
  constructor
  · rintro ⟨term, hterm, heval⟩
    obtain ⟨previous, _, hterms⟩ := List.mem_flatMap.mp hterm
    obtain ⟨args, _, rfl⟩ := List.mem_map.mp hterms
    simp only [rowTerm, UnboundedFormula.eval_both, Bool.and_eq_true, UnboundedFormula.eval_all,
      input_equals_spec, code_equals_spec] at heval
    obtain ⟨hargs, hprevious, hnext⟩ := heval
    rw [hprevious, hnext, gateValue]
    exact congrArg (fun f => previous * localExtension c.valid f) (funext hargs).symm
  · intro hnext
    let previous := productValue code v j.castSucc
    let args (i : Fin c.arity) := (history ++ witnessValues v)[c.wire i]?.getD 0
    refine ⟨rowTerm code history c j previous args, ?_, ?_⟩
    · exact List.mem_flatMap.mpr ⟨previous, hfield _, List.mem_map.mpr ⟨args, tuples_complete field hfield _, rfl⟩⟩
    · simp only [rowTerm, UnboundedFormula.eval_both, Bool.and_eq_true, UnboundedFormula.eval_all,
        input_equals_spec, code_equals_spec]
      exact ⟨fun _ => rfl, rfl, hnext⟩

omit [DecidableEq F] in
private theorem output_formula_spec (field : List F) (hfield : ∀ x, x ∈ field)
    (code : F ≃ (Fin h → Bool)) (coord : F →+ ZMod 2) (v : Wire w gates h → Bool) :
    (outputFormula field code coord).eval v = true ↔ coord (productValue code v (Fin.last gates)) = 1 := by
  unfold outputFormula
  rw [any_list_spec]
  constructor
  · rintro ⟨term, hterm, heval⟩
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hterm
    by_cases hp : coord p = 1
    · simp only [hp, ite_true, code_equals_spec] at heval
      rw [heval, hp]
    · simp [hp] at heval
  · intro hp
    let p := productValue code v (Fin.last gates)
    refine ⟨codeEquals code (Fin.last gates) p, ?_, (code_equals_spec code v _ _).mpr rfl⟩
    exact List.mem_map.mpr ⟨p, hfield p, ite_eq_left hp⟩

omit [DecidableEq F] in
private theorem running_product_succ (cs : List Constraint) (x : List F) (j : Fin cs.length) :
    runningProduct cs x (j.val + 1) = runningProduct cs x j.val * gateValue cs[j.val] x := by
  unfold runningProduct
  rw [List.take_succ_eq_append_getElem j.isLt, List.map_append, List.prod_append]
  simp

/-- The Boolean checker accepts exactly the correct cumulative products
and the required final coordinate. -/
theorem compile_accepts_iff (field : List F) (hfield : ∀ x, x ∈ field)
    (code : F ≃ (Fin h → Bool)) (coord : F →+ ZMod 2) (cs : List Constraint) (history : List F)
    (v : Wire w cs.length h → Bool) :
    (compile w field code coord cs history).eval v = true ↔
      (∀ j : Fin (cs.length + 1),
        productValue code v j = runningProduct cs (history ++ witnessValues v) j.val) ∧
      coord (traceValue cs (history ++ witnessValues v)) = 1 := by
  simp only [compile, UnboundedFormula.eval_both, Bool.and_eq_true, UnboundedFormula.eval_all,
    code_equals_spec, row_formula_spec field hfield, output_formula_spec field hfield]
  constructor
  · rintro ⟨hinit, hrows, hout⟩
    have hproducts (j : Fin (cs.length + 1)) :
        productValue code v j = runningProduct cs (history ++ witnessValues v) j.val := by
      induction j using Fin.induction with
      | zero => exact hinit
      | succ j ih =>
        rw [hrows j, ih]
        exact (running_product_succ cs _ j).symm
    rw [hproducts (Fin.last cs.length)] at hout
    exact ⟨hproducts, by simpa [runningProduct, traceValue] using hout⟩
  · rintro ⟨hproducts, hout⟩
    refine ⟨hproducts 0, fun j => ?_, ?_⟩
    · rw [hproducts j.succ, hproducts j.castSucc]
      exact running_product_succ cs _ j
    · rw [hproducts (Fin.last cs.length)]
      simpa [runningProduct, traceValue] using hout

omit [DecidableEq F] in
private theorem witness_values_append (witness : Fin w → Bool)
    (cert : Fin ((gates + 1) * h) → Bool) :
    witnessValues (F := F) (Fin.append witness cert) = List.ofFn (fun i => bit (witness i)) := by
  simp [witnessValues, witnessWire]

omit [Field F] [DecidableEq F] in
private theorem certificates_eq_of_values_eq (code : F ≃ (Fin h → Bool)) (witness : Fin w → Bool)
    {c d : Fin ((gates + 1) * h) → Bool}
    (h : ∀ j, productValue code (Fin.append witness c) j = productValue code (Fin.append witness d) j) :
    c = d := by
  funext i
  obtain ⟨⟨j, k⟩, rfl⟩ := finProdFinEquiv.surjective i
  have he := congrFun (congrArg code (h j)) k
  simpa [productValue, productWire] using he

omit [DecidableEq F] in
private theorem certified_product_value (code : F ≃ (Fin h → Bool)) (cs : List Constraint)
    (history : List F) (witness : Fin w → Bool) (j : Fin (cs.length + 1)) :
    productValue code (Fin.append witness (productCertificate code cs history witness)) j =
      runningProduct cs (history ++ List.ofFn (fun i => bit (witness i))) j.val := by
  apply code.injective
  funext k
  simp [productValue, productWire, productCertificate]

/-- For a fixed guessed Boolean suffix, the compiler accepts precisely
the correct encoded product certificate when the selected coordinate is one. -/
theorem compiled_certificate_iff (field : List F) (hfield : ∀ x, x ∈ field)
    (code : F ≃ (Fin h → Bool)) (coord : F →+ ZMod 2) (cs : List Constraint)
    (history : List F) (witness : Fin w → Bool) (cert : Fin ((cs.length + 1) * h) → Bool) :
    (compiledCircuit w field code coord cs history).eval (Fin.append witness cert) = true ↔
      cert = productCertificate code cs history witness ∧
      coord (traceValue cs (history ++ List.ofFn (fun i => bit (witness i)))) = 1 := by
  rw [compiledCircuit, BooleanCircuit.eval_ofFormula, compile_accepts_iff field hfield, witness_values_append]
  constructor
  · rintro ⟨hvalues, hresult⟩
    exact ⟨certificates_eq_of_values_eq code witness
      (fun j => (hvalues j).trans (certified_product_value code cs history witness j).symm), hresult⟩
  · rintro ⟨rfl, hresult⟩
    exact ⟨certified_product_value code cs history witness, hresult⟩

omit [DecidableEq F] in
private theorem coordinate_count_sum (coord : F →+ ZMod 2) (cs : List Constraint)
    (history : List F) (w : Nat) :
    coordinateTailCount coord cs history w =
      ∑ ys : Fin w → Bool, (coord (traceValue cs (history ++ List.ofFn (fun i => bit (ys i))))).val := by
  induction w generalizing history with
  | zero =>
    have : Unique (Fin 0 → Bool) := ⟨⟨Fin.elim0⟩, fun _ => funext fun i => Fin.elim0 i⟩
    simp [coordinateTailCount, List.ofFn_zero]
  | succ w ih =>
    rw [coordinateTailCount, ih, ih]
    let e := Fin.consEquiv (fun _ : Fin (w + 1) => Bool)
    let value (ys : Fin (w + 1) → Bool) :=
      (coord (traceValue cs (history ++ List.ofFn (fun i => bit (ys i))))).val
    change _ = ∑ ys, value ys
    rw [← Equiv.sum_comp e value, Fintype.sum_prod_type, Fintype.sum_bool]
    have hv (b : Bool) (ys : Fin w → Bool) :
        value (e (b, ys)) =
          (coord (traceValue cs ((history ++ [bit b]) ++ List.ofFn (fun i => bit (ys i))))).val := by
      change value (Fin.cons b ys) = _
      simp [value, List.ofFn_succ, List.append_assoc]
    simp [hv, bit, add_comm]

private theorem binary_coordinate_count (z : ZMod 2) : indicator (z = 1) 1 = z.val := by
  have hz : z.val = 0 ∨ z.val = 1 := by have h := ZMod.val_lt z; omega
  have he := ZMod.natCast_zmod_val z
  rcases hz with h | h
  · have hz' : z = 0 := by simpa [h] using he.symm
    rw [indicator_false (by simp [hz']), h]
  · have hz' : z = 1 := by simpa [h] using he.symm
    rw [indicator_true hz', h]

/-- The compiled ordinary Boolean circuit has exactly as many satisfying
assignments as there are Boolean suffixes accepted by the selected field coordinate. -/
theorem compiled_coordinate_accepting_count (field : List F) (hfield : ∀ x, x ∈ field)
    (code : F ≃ (Fin h → Bool)) (coord : F →+ ZMod 2) (cs : List Constraint)
    (history : List F) (w : Nat) :
    (∑ v : Wire w cs.length h → Bool,
      indicator ((compiledCircuit w field code coord cs history).eval v = true) 1) =
      coordinateTailCount coord cs history w := by
  classical
  let e := Fin.appendEquiv (α := Bool) w ((cs.length + 1) * h)
  rw [← Equiv.sum_comp e (fun v => indicator ((compiledCircuit w field code coord cs history).eval v = true) 1),
    Fintype.sum_prod_type, coordinate_count_sum]
  apply Finset.sum_congr rfl
  intro witness _
  change (∑ cert : Fin ((cs.length + 1) * h) → Bool,
      indicator ((compiledCircuit w field code coord cs history).eval (Fin.append witness cert) = true) 1) = _
  rw [Finset.sum_eq_single (productCertificate code cs history witness)]
  · simp only [compiled_certificate_iff field hfield, eq_self, true_and]
    exact binary_coordinate_count _
  · intro cert _ hcert
    apply indicator_false
    intro haccept
    exact hcert ((compiled_certificate_iff field hfield code coord cs history witness cert).mp haccept).1
  · simp

omit [Field F] [DecidableEq F] in
private theorem tuples_length (field : List F) (n : Nat) :
    (tuples field n).length = field.length ^ n := by
  induction n with
  | zero => simp [tuples]
  | succ n ih =>
    simp [tuples, ih, pow_succ, Nat.mul_comm]

private theorem any_list_size_le {I : Type} (p : List (UnboundedFormula I)) (b : Nat)
    (hp : ∀ f ∈ p, f.size ≤ b) : (anyList p).size ≤ 1 + p.length * b :=
  UnboundedFormula.size_any_le _ b (fun j => hp p[j.val] (List.getElem_mem j.isLt))

omit [Field F] [DecidableEq F] in
private theorem code_equals_size (code : F ≃ (Fin h → Bool)) (j : Fin (gates + 1)) (x : F) :
    (codeEquals (w := w) code j x).size ≤ 1 + 2 * h := by
  have hg : (codeEquals (w := w) code j x).size ≤ 1 + h * 2 := by
    apply UnboundedFormula.size_all_le _ 2
    intro i
    cases code x i <;> simp
  omega

private theorem input_equals_size (history : List F) (i : Nat) (x : F) :
    (inputEquals (w := w) (gates := gates) (h := h) history i x).size ≤ 2 := by
  unfold inputEquals
  split
  · simp
  · split
    · dsimp only
      split
      · simp
      · split <;> simp
    · simp

private theorem row_term_size (code : F ≃ (Fin h → Bool)) (history : List F)
    (c : Constraint) (hc : c.arity ≤ 3) (j : Fin gates) (previous : F) (args : Fin c.arity → F) :
    (rowTerm (w := w) code history c j previous args).size ≤ 11 + 4 * h := by
  have hargs : (UnboundedFormula.all (fun i => inputEquals (w := w) (gates := gates) (h := h)
      history (c.wire i) (args i))).size ≤ 1 + c.arity * 2 :=
    UnboundedFormula.size_all_le _ _ fun i => input_equals_size _ _ _
  have hbefore := code_equals_size (w := w) code j.castSucc previous
  have hafter := code_equals_size (w := w) code j.succ (previous * localExtension c.valid args)
  rw [rowTerm, UnboundedFormula.size_both, UnboundedFormula.size_both]
  omega

private theorem row_formula_size (field : List F) (hfield : 0 < field.length)
    (code : F ≃ (Fin h → Bool)) (history : List F) (c : Constraint) (hc : c.arity ≤ 3) (j : Fin gates) :
    (rowFormula (w := w) field code history c j).size ≤ 1 + field.length ^ 4 * (11 + 4 * h) := by
  unfold rowFormula
  have htable (f : UnboundedFormula (Wire w gates h)) (hf : f ∈ field.flatMap fun previous =>
      (tuples field c.arity).map fun args => rowTerm code history c j previous args) : f.size ≤ 11 + 4 * h := by
    obtain ⟨previous, _, hp⟩ := List.mem_flatMap.mp hf
    obtain ⟨args, _, rfl⟩ := List.mem_map.mp hp
    exact row_term_size code history c hc j previous args
  refine (any_list_size_le _ _ htable).trans ?_
  apply Nat.add_le_add_left _ 1
  apply Nat.mul_le_mul_right
  have hlength : (field.flatMap fun previous =>
      (tuples field c.arity).map fun args => rowTerm (w := w) code history c j previous args).length =
      field.length ^ (c.arity + 1) := by
    simp [tuples_length, pow_succ, Nat.mul_comm]
  rw [hlength]
  exact Nat.pow_le_pow_right hfield (by omega)

omit [DecidableEq F] in
private theorem output_formula_size (field : List F) (code : F ≃ (Fin h → Bool)) (coord : F →+ ZMod 2) :
    (outputFormula (w := w) (gates := gates) field code coord).size ≤ 1 + field.length * (1 + 2 * h) := by
  unfold outputFormula
  rw [← List.length_map (f := fun x => if coord x = 1 then
    codeEquals (w := w) code (Fin.last gates) x else UnboundedFormula.literal false)]
  apply any_list_size_le
  intro f hf
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hf
  split
  · exact code_equals_size code _ _
  · simp

/-- The evaluator circuit uses polynomially many Boolean gates in the
field size and the original constraint count when all local arities are at most three. -/
theorem compiled_coordinate_formula_size (field : List F) (hfield : 0 < field.length)
    (code : F ≃ (Fin h → Bool)) (coord : F →+ ZMod 2) (cs : List Constraint)
    (hlocal : ∀ c ∈ cs, c.arity ≤ 3) (history : List F) (w : Nat) :
    (compile w field code coord cs history).size ≤
      5 + 2 * h + cs.length * (1 + field.length ^ 4 * (11 + 4 * h)) + field.length * (1 + 2 * h) := by
  have hinit := code_equals_size (w := w) (gates := cs.length) code 0 1
  have hrows :
      (UnboundedFormula.all
        (fun j : Fin cs.length => rowFormula (w := w) field code history cs[j.val] j)).size ≤
        1 + cs.length * (1 + field.length ^ 4 * (11 + 4 * h)) :=
    UnboundedFormula.size_all_le _ _ fun j =>
      row_formula_size field hfield code history _ (hlocal _ (List.getElem_mem j.isLt)) j
  have hout := output_formula_size (w := w) (gates := cs.length) field code coord
  rw [compile, UnboundedFormula.size_both, UnboundedFormula.size_both]
  omega

end NPOracle.LocalArithmetization.CoordinateCircuit
