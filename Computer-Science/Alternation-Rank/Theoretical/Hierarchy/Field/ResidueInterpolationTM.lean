import Theoretical.Hierarchy.Field.ResidueInterpolationTMModel
import Theoretical.Hierarchy.Field.ResidueLookupTM

open scoped BigOperators

namespace NPOracle.UnboundedFormula

theorem rename_inputs_eval {A B : Type} (wire : A → B) (p : UnboundedFormula A) (v : B → Bool) :
    (p.renameInputs wire).eval v = p.eval (fun i => v (wire i)) := by
  induction p with
  | literal b => rfl
  | input i => rfl
  | neg p ih => simp [renameInputs, ih]
  | all f ih =>
    apply Bool.eq_iff_iff.mpr
    simp [renameInputs, ih]
  | any f ih =>
    apply Bool.eq_iff_iff.mpr
    simp [renameInputs, ih]

theorem rename_inputs_size {A B : Type} (wire : A → B) (p : UnboundedFormula A) :
    (p.renameInputs wire).size = p.size := by
  induction p with
  | literal b => rfl
  | input i => rfl
  | neg p ih => simp [renameInputs, ih]
  | all f ih => simp [renameInputs, size, ih]
  | any f ih => simp [renameInputs, size, ih]

end NPOracle.UnboundedFormula

namespace NPOracle.BinaryResidue

open StateTransition

private theorem interpolation_input_projection {h D : Nat} (point : Coefficients h)
    (samples : Fin (D + 1) → Coefficients h) (j : Fin (D + 1)) :
    (fun i => interpolationInput point samples (termInputWire j i)) =
      Fin.append (vectorCode h point) (vectorCode h (samples j)) := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · simp [interpolationInput, termInputWire]
  · rw [termInputWire, Fin.addCases_right, Fin.append_right]
    simp [interpolationInput]

private theorem term_rule_eval {h D : Nat} (modulus : Coefficients h) (nodes : Fin (D + 1) → Coefficients h)
    (point : Coefficients h) (samples : Fin (D + 1) → Coefficients h) (coordinate : Fin h) (j : Fin (D + 1)) :
    lagrangeRule modulus nodes coordinate j (fun i => interpolationInput point samples (termInputWire j i)) =
      coefficientBit (lagrangeTerm modulus nodes j point (samples j) coordinate) := by
  rw [interpolation_input_projection, lagrangeRule]
  have hp : (fun i => Fin.append (vectorCode h point) (vectorCode h (samples j)) (i.castAdd h)) = vectorCode h point :=
    funext (Fin.append_left _ _)
  have hs : (fun i => Fin.append (vectorCode h point) (vectorCode h (samples j)) (i.natAdd h)) = vectorCode h (samples j) :=
    funext (Fin.append_right _ _)
  rw [hp, hs, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private theorem coefficient_bit_add (a b : ZMod 2) :
    coefficientBit (a + b) = Bool.xor (coefficientBit a) (coefficientBit b) := by
  rw [← coefficientCode.symm_apply_apply a, ← coefficientCode.symm_apply_apply b]
  cases coefficientCode a <;> cases coefficientCode b <;> decide

private theorem sum_codes_at {h : Nat} (xs : List (Coefficients h)) (i : Fin h) :
    sumCodes xs i = (xs.map (fun x => x i)).sum := by
  induction xs with
  | nil => rfl
  | cons a tail ih =>
    change a i + sumCodes tail i = a i + _
    rw [ih]
    rfl

/-- The straight-line circuit evaluates the requested interpolation bit.
Each parity gate reads its already computed terms and previous sum. -/
theorem interpolation_bit_circuit_eval {h D : Nat} (modulus : Coefficients h)
    (nodes samples : Fin (D + 1) → Coefficients h) (point : Coefficients h) (i : Fin h) :
    (interpolationBitCircuit modulus nodes i).eval (interpolationInput point samples) =
      coefficientBit (interpolateValue modulus nodes samples point i) := by
  let n := (D + 2) * h
  let q := D + 1
  let circuit := interpolationBitCircuit modulus nodes i
  let input := interpolationInput point samples
  let val := circuit.values input circuit.gateCount le_rfl
  let coeff (j : Fin q) := lagrangeTerm modulus nodes j point (samples j) i
  let coefficient (j : Nat) := if hj : j < q then coeff ⟨j, hj⟩ else 0
  have hrun : circuit.Runs input val := circuit.values_run input
  have hcnt : circuit.gateCount = q + q := rfl
  have hterm (j : Fin q) : val ⟨n + j.val, by rw [hcnt]; omega⟩ = coefficientBit (coeff j) := by
    let gate : Fin circuit.gateCount := ⟨j, by rw [hcnt]; omega⟩
    have hpos : gate.val < D + 1 := j.isLt
    have hg : circuit.gate gate = termGateFormula modulus nodes i j gate.val := by
      simp only [circuit, interpolationBitCircuit, dite_eq_left hpos]
      rfl
    have he : gate.natAdd n = ⟨n + j.val, by rw [hcnt]; omega⟩ := Fin.ext rfl
    rw [← he, hrun.2, hg, termGateFormula, UnboundedFormula.rename_inputs_eval]
    have hreads : (fun k => val ⟨((termInputWire j k).castAdd gate.val).val, by
        change (termInputWire j k).val < n + circuit.gateCount
        exact (termInputWire j k).isLt.trans_le (Nat.le_add_right _ _)⟩) =
          fun k => input (termInputWire j k) := by
      funext k
      exact hrun.1 (termInputWire j k)
    rw [hreads]
    rw [← BooleanCircuit.eval_ofFormula]
    change (lookupCircuit (lagrangeRule modulus nodes i j)).eval _ = _
    rw [lookup_circuit_eval]
    exact term_rule_eval modulus nodes point samples i j
  have hprefix (j : Nat) (hj : j < q) : val ⟨n + (q + j), by rw [hcnt]; omega⟩ =
      coefficientBit (∑ k ∈ Finset.range (j + 1), coefficient k) := by
    induction j with
    | zero =>
      let gate : Fin circuit.gateCount := ⟨q, by rw [hcnt]; dsimp [q]; omega⟩
      have he : gate.natAdd n = ⟨n + (q + 0), by rw [hcnt]; omega⟩ := Fin.ext rfl
      rw [← he, hrun.2]
      have hg : circuit.gate gate = .input ⟨n, by have hg := gate.isLt; dsimp [gate, q] at *; omega⟩ := by
        simp [circuit, interpolationBitCircuit, gate, q, n, parityGateFormula]
      rw [hg, UnboundedFormula.eval_input]
      rw [Finset.sum_range_one]
      simpa only [coefficient, dite_eq_left hj, Nat.add_zero] using hterm ⟨0, hj⟩
    | succ j ih =>
      let gate : Fin circuit.gateCount := ⟨q + (j + 1), by rw [hcnt]; omega⟩
      have he : gate.natAdd n = ⟨n + (q + (j + 1)), by rw [hcnt]; omega⟩ := Fin.ext rfl
      have hbranch : ¬ gate.val < D + 1 := by dsimp [gate, q]; omega
      have hleft : n + (q + j) < n + gate.val := by dsimp [gate]; omega
      have hright : n + (j + 1) < n + gate.val := by dsimp [gate, q]; omega
      have hg : circuit.gate gate = UnboundedFormula.xor (.input ⟨n + (q + j), hleft⟩)
          (.input ⟨n + (j + 1), hright⟩) := by
        simp only [circuit, interpolationBitCircuit, dite_eq_right hbranch, parityGateFormula]
        simp [gate, q, n]
      rw [← he, hrun.2, hg, UnboundedFormula.eval_xor, UnboundedFormula.eval_input, UnboundedFormula.eval_input]
      rw [ih (by omega), hterm ⟨j + 1, hj⟩, Finset.sum_range_succ coefficient (j + 1), coefficient_bit_add]
      simp only [coefficient, dite_eq_left hj]
  have hout : circuit.output = ⟨n + (q + D), by rw [hcnt]; dsimp [q]; omega⟩ := by
    apply Fin.ext
    simp [circuit, interpolationBitCircuit, n, q]
  have hsum : (∑ k ∈ Finset.range q, coefficient k) = interpolateValue modulus nodes samples point i := by
    rw [Finset.sum_range]
    change (∑ j : Fin q, coefficient j) = (sumCodes (List.ofFn fun j => lagrangeTerm modulus nodes j point (samples j))) i
    rw [sum_codes_at, List.map_ofFn, List.sum_ofFn]
    apply Finset.sum_congr rfl
    intro j _
    simp [coefficient, coeff, j.isLt]
  change val circuit.output = _
  rw [hout, hprefix D (by dsimp [q]; omega), hsum]

private theorem lookup_formula_bound {n : Nat} (rule : (Fin n → Bool) → Bool) :
    (lookupFormula rule).size ≤ lookupNodeBound n := by
  have h := lookup_circuit_nodes rule
  simpa [lookupCircuit, BooleanCircuit.formulaNodes, BooleanCircuit.ofFormula, List.finRange_succ] using h

private theorem sum_map_bound {A : Type} (xs : List A) (f : A → Nat) (bound : Nat)
    (h : ∀ x ∈ xs, f x ≤ bound) : (xs.map f).sum ≤ xs.length * bound := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- The interpolation circuit has a linear number of term and parity
gates, with each lookup table ranging over two encoded field values. -/
theorem interpolation_bit_circuit_nodes {h D : Nat} (modulus : Coefficients h)
    (nodes : Fin (D + 1) → Coefficients h) (i : Fin h) :
    (interpolationBitCircuit modulus nodes i).formulaNodes ≤ interpolationNodeBound h D := by
  let circuit := interpolationBitCircuit modulus nodes i
  let bound := lookupNodeBound (h + h) + 9
  have hgate (g : Fin circuit.gateCount) : (circuit.gate g).size ≤ bound := by
    change (if hg : g.val < D + 1 then termGateFormula modulus nodes i ⟨g.val, hg⟩ g.val
      else parityGateFormula (n := (D + 2) * h) (terms := D + 1) (Nat.not_lt.mp hg) g.isLt).size ≤ bound
    split
    · rw [termGateFormula, UnboundedFormula.rename_inputs_size]
      exact (lookup_formula_bound _).trans (Nat.le_add_right _ _)
    · dsimp only [parityGateFormula]
      split <;> simp [UnboundedFormula.xor, bound]
  change ((List.finRange circuit.gateCount).map (fun j => (circuit.gate j).size)).sum ≤ circuit.gateCount * bound
  have h := sum_map_bound (List.finRange circuit.gateCount) (fun j => (circuit.gate j).size) bound (fun j _ => hgate j)
  simpa only [List.length_finRange] using h

/-- With the encoded straight-line circuit on its program tape, the actual
finite TM₂ evaluator computes a complete interpolation output bit in the
stated number of machine steps. -/
theorem interpolation_bit_tm_clock {h D : Nat} (modulus : Coefficients h)
    (nodes samples : Fin (D + 1) → Coefficients h) (point : Coefficients h) (i : Fin h)
    (rest : List CircuitEvalTM.Token) (results : List Bool) :
    Nonempty (StateTransition.EvalsToInTime CircuitEvalTM.machine.step
      (CircuitEvalTM.ready (CircuitEvalTM.encodedCircuit (interpolationBitCircuit modulus nodes i)
        (interpolationInput point samples) ++ rest) [] results)
      (some (CircuitEvalTM.ready rest [] (coefficientBit (interpolateValue modulus nodes samples point i) :: results)))
      (interpolationClock h D)) := by
  let circuit := interpolationBitCircuit modulus nodes i
  obtain ⟨run⟩ := CircuitEvalTM.execute_encoded_circuit circuit (interpolationInput point samples) rest results
  have he : circuit.eval (interpolationInput point samples) = coefficientBit (interpolateValue modulus nodes samples point i) :=
    interpolation_bit_circuit_eval modulus nodes samples point i
  rw [he] at run
  refine ⟨⟨run.toEvalsTo, run.steps_le_m.trans ?_⟩⟩
  have hgate : circuit.gateCount = (D + 1) + (D + 1) := rfl
  have hsize : circuit.formulaNodes ≤ interpolationNodeBound h D := interpolation_bit_circuit_nodes modulus nodes i
  rw [CircuitEvalTM.circuitTime, interpolationClock, hgate]
  gcongr

end NPOracle.BinaryResidue
