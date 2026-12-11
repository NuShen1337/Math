import Theoretical.Tiling.TilingFormulaEncodingModel
import Theoretical.Tiling.TilingInput
import Theoretical.Machines.Circuits.FormulaWireBlockTM
import Theoretical.Tiling.TilingSignWord

namespace NPOracle.GridTiling.TilingFormulaEncoding

open ThresholdEncoding FormulaWireBlockTM

private theorem encode_wire {q : Nat} (i : Fin q) :
    encodeFormula (.input i) = wire i.val := rfl

private theorem encode_literal {q : Nat} (b : Bool) :
    encodeFormula (.literal b : UnboundedFormula (Fin q)) = literal b := rfl

private theorem encode_neg {q : Nat} (p : UnboundedFormula (Fin q)) :
    encodeFormula (.neg p) = neg (encodeFormula p) := rfl

private theorem encode_all {q n : Nat} (p : Fin n → UnboundedFormula (Fin q)) :
    encodeFormula (.all p) = all (encodeFormula ∘ p) := rfl

private theorem encode_any {q n : Nat} (p : Fin n → UnboundedFormula (Fin q)) :
    encodeFormula (.any p) = any (encodeFormula ∘ p) := rfl

private theorem encode_both {q : Nat} (p r : UnboundedFormula (Fin q)) :
    encodeFormula (UnboundedFormula.both p r) = both (encodeFormula p) (encodeFormula r) := by
  unfold UnboundedFormula.both both
  rw [encode_all]
  congr 1
  funext i
  refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

private theorem encode_either {q : Nat} (p r : UnboundedFormula (Fin q)) :
    encodeFormula (UnboundedFormula.either p r) = either (encodeFormula p) (encodeFormula r) := by
  unfold UnboundedFormula.either either
  rw [encode_any]
  congr 1
  funext i
  refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

private theorem encode_agree {q : Nat} (p r : UnboundedFormula (Fin q)) :
    encodeFormula (UnboundedFormula.agree p r) = agree (encodeFormula p) (encodeFormula r) := by
  simp only [UnboundedFormula.agree, agree, encode_both, encode_either, encode_neg]

private theorem encode_xor {q : Nat} (p r : UnboundedFormula (Fin q)) :
    encodeFormula (UnboundedFormula.xor p r) = xor (encodeFormula p) (encodeFormula r) := by
  simp only [UnboundedFormula.xor, xor, encode_both, encode_either, encode_neg]

private theorem encode_select {q : Nat} (p y n : UnboundedFormula (Fin q)) :
    encodeFormula (UnboundedFormula.select p y n) = select (encodeFormula p) (encodeFormula y) (encodeFormula n) := by
  simp only [UnboundedFormula.select, select, encode_both, encode_either, encode_neg]

def consecutiveInputs {q n : Nat} (base : Nat) (fit : base + n ≤ q) (j : Fin n) : UnboundedFormula (Fin q) :=
  .input ⟨base + j.val, by have := j.isLt; omega⟩

theorem encode_term {q n : Nat} (base : Nat) (fit : base + n ≤ q) (bound : Nat) (pivot : Fin n) :
    encodeFormula (UnboundedFormula.ltTerm (consecutiveInputs base fit) bound pivot) =
      term base (binaryTranscript n bound) pivot := by
  unfold UnboundedFormula.ltTerm term
  by_cases bit : binaryTranscript n bound pivot = true
  · simp only [bit, ite_true, encode_both, encode_neg, consecutiveInputs, encode_wire, prefix_bits _ _ _ fit]
  · simp only [bit, Bool.false_eq_true, ite_false, encode_literal]

theorem encode_comparison {q n : Nat} (base : Nat) (fit : base + n ≤ q) (bound : Nat) :
    encodeFormula (UnboundedFormula.wordLt (consecutiveInputs base fit) bound) = comparison base n bound := by
  by_cases within : 2 ^ n ≤ bound
  · simp only [UnboundedFormula.wordLt, comparison, within, ite_true, encode_literal]
  · simp only [UnboundedFormula.wordLt, comparison, within, ite_false, encode_any, Function.comp_def, encode_term]

theorem encode_predecessor {q n : Nat} (base : Nat) (fit : base + n ≤ q) (pos : Fin n) :
    encodeFormula (UnboundedFormula.wordPred (consecutiveInputs base fit) pos) = predecessor base pos := by
  unfold UnboundedFormula.wordPred predecessor
  rw [encode_xor]
  unfold consecutiveInputs
  rw [← borrow_bits base pos fit]
  rfl

variable {w d : Nat}

private theorem fitRow (w d : Nat) : 0 + w ≤ queryCount w d := by rw [query_count]; omega
private theorem fitColumn (w d : Nat) : w + w ≤ queryCount w d := by rw [query_count]; omega

private theorem row_inputs (w d : Nat) : @Shallow.rowInput w d = consecutiveInputs 0 (fitRow w d) := by
  funext j
  change UnboundedFormula.input (⟨j.val, _⟩ : Fin (queryCount w d)) =
    UnboundedFormula.input (⟨0 + j.val, _⟩ : Fin (queryCount w d))
  exact congrArg UnboundedFormula.input (Fin.ext (Nat.zero_add _).symm)

private theorem column_inputs (w d : Nat) : @Shallow.columnInput w d = consecutiveInputs w (fitColumn w d) := by
  funext j
  rfl

private theorem fitAxis (w d : Nat) (vertical : Bool) : axisBase w vertical + w ≤ queryCount w d := by
  cases vertical
  · exact fitColumn w d
  · exact fitRow w d

private theorem axis_inputs (w d : Nat) (vertical : Bool) :
    @Shallow.axisInput w d vertical = consecutiveInputs (axisBase w vertical) (fitAxis w d vertical) := by
  cases vertical
  · exact column_inputs w d
  · exact row_inputs w d

private theorem encode_inside (T : Instance w d) : encodeFormula (Shallow.insideFormula T) = inside T := by
  simp only [Shallow.insideFormula, inside, encode_both, row_inputs, column_inputs, encode_comparison]

private theorem encode_border_at {w d : Nat} (base : Nat) (fit : base + w ≤ queryCount w d) (side : Nat) :
    encodeFormula (Shallow.borderFormula (consecutiveInputs base fit) side) = border base w side := by
  simp only [Shallow.borderFormula, border, encode_either, encode_neg, encode_comparison]

private theorem encode_legal (T : Instance w d) (tile : Fin d) :
    encodeFormula (Shallow.legalFormula T tile) = legal T tile := by
  simp only [Shallow.legalFormula, legal, encode_both, encode_either, encode_neg, encode_literal,
    row_inputs, column_inputs, encode_inside, encode_border_at]

private theorem encode_low {q n : Nat} (base : Nat) (fit : base + n ≤ q) :
    encodeFormula (Shallow.lowBit (consecutiveInputs base fit)) = lowWire base n := by
  cases n <;> rfl

private theorem encode_parity (w d : Nat) (m : Matching) :
    encodeFormula (@Shallow.parityFormula w d m) = parity w m := by
  simp only [Shallow.parityFormula, parity, encode_agree, encode_literal, axis_inputs, encode_low]

private theorem encode_incoming (T : Instance w d) (m : Matching) :
    encodeFormula (Shallow.incomingFormula T m) = incoming T m := by
  simp only [Shallow.incomingFormula, incoming, encode_both, encode_neg, encode_inside, encode_parity,
    axis_inputs, encode_comparison]

private theorem encode_outgoing (T : Instance w d) (m : Matching) :
    encodeFormula (Shallow.outgoingFormula T m) = outgoing T m := by
  simp only [Shallow.outgoingFormula, outgoing, encode_both, encode_inside, encode_parity, axis_inputs,
    encode_comparison]

private theorem encode_keyAddress (T : Instance w d) (m : Matching) (slot : Fin (w + w)) :
    encodeFormula (Shallow.keyAddressFormula T m slot) = keyAddress T m slot := by
  by_cases vertical : m.1
  · simp only [Shallow.keyAddressFormula, keyAddress, vertical, ite_true]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) slot
    · simp only [Fin.append_left, encode_select, row_inputs, encode_predecessor, encode_incoming,
        consecutiveInputs, encode_wire, Nat.zero_add]
    · simp only [Fin.append_right, column_inputs]
      rfl
  · simp only [Shallow.keyAddressFormula, keyAddress, vertical, Bool.false_eq_true, ite_false]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) slot
    · simp only [Fin.append_left, row_inputs, consecutiveInputs, encode_wire, Nat.zero_add]
    · simp only [Fin.append_right, encode_select, column_inputs, encode_predecessor, encode_incoming]
      rfl

private theorem encode_feature (T : Instance w d) (f : Feature w) :
    encodeFormula (Shallow.featureFormula T f) = feature T f := by
  rcases f with _ | ⟨m, _ | bit⟩
  · rfl
  · simp only [Shallow.featureFormula, feature, encode_either, encode_incoming, encode_outgoing]
  · exact encode_keyAddress T m bit

private theorem encode_check (T : Instance w d) (tile : Fin d) (f : Check d) :
    encodeFormula (Shallow.checkFormula T tile f) = check T tile f := by
  rcases f with a | ⟨m, a, b⟩
  · rfl
  · by_cases allowed : permitted T m.1 a b = true
    · simp only [Shallow.checkFormula, check, allowed, ite_true, encode_literal]
    · simp only [Shallow.checkFormula, check, allowed, Bool.false_eq_true, ite_false, encode_either, encode_both, encode_literal,
        encode_outgoing, encode_incoming]

private theorem encode_featureTests (T : Instance w d) (slot : Fin (Fintype.card (Feature w))) :
    encodeFormula (Shallow.featureAgreement T slot) = featureTests T slot := by
  simp only [Shallow.featureAgreement, featureTests, encode_agree, encode_feature, encode_wire, featureWire,
    Equiv.apply_symm_apply]
  rfl

private theorem encode_checkTests (T : Instance w d) (tile : Fin d) (slot : Fin (Fintype.card (Check d))) :
    encodeFormula (Shallow.checkAgreement T tile slot) = checkTests T tile slot := by
  simp only [Shallow.checkAgreement, checkTests, encode_agree, encode_check, encode_wire, checkWire,
    Equiv.apply_symm_apply]
  rfl

private theorem encode_record (T : Instance w d) (tile : Fin d) :
    encodeFormula (Shallow.recordFormula T tile) = record T tile := by
  simp only [Shallow.recordFormula, record, encode_both, encode_neg, encode_all, Function.comp_def,
    encode_featureTests, encode_checkTests, Shallow.clockInput, encode_wire]
  rfl

theorem encode_output (T : Instance w d) : encodeFormula (Shallow.outputFormula T) = formula T := by
  simp only [Shallow.outputFormula, formula, encode_any, Function.comp_def, encode_both, encode_legal, encode_record]

theorem encode_output_circuit (T : Instance w d) :
    ActualRankEncoding.encodeCircuit (globalTilingInstance T).outputCircuit = circuit T := by
  change ActualRankEncoding.encodeCircuit (BooleanCircuit.ofFormula (Shallow.outputFormula T)) = _
  rw [formula_circuit_code, encode_output]
  rfl

theorem encode_reduction_fields (T : Instance w d) :
    encodeGlobalTiling T = unary (queryCount w d) ++ TilingSignWord.planes (TilingSignWord.roles w d) ++
      circuit T ++ encodeNat (2 * (T.side * T.side)) := by
  rw [TilingSignWord.planes_encode, ← encode_output_circuit]
  rfl

end NPOracle.GridTiling.TilingFormulaEncoding
