import Theoretical.Tiling.TilingShallowModel
import Theoretical.Tiling.TilingCircuit
import Theoretical.Machines.Circuits.UnboundedFormula

namespace NPOracle.GridTiling.Shallow

open UnboundedFormula

variable {w d : Nat}

private theorem compare_eval {α : Type} {n : Nat} (a : Fin n → UnboundedFormula α)
    (b : Fin n → BoolFormula α) (h : ∀ i, (a i).lower = b i) (k : Nat) (v : α → Bool) :
    (wordLt a k).eval v = (BoolFormula.wordLt b k).eval v := by
  apply Bool.eq_iff_iff.mpr
  rw [wordLt_correct, BoolFormula.wordLt_correct]
  simp only [eval, h]

private theorem pred_eval {α : Type} {n : Nat} (a : Fin n → UnboundedFormula α)
    (b : Fin n → BoolFormula α) (h : ∀ i, (a i).lower = b i) (i : Fin n) (v : α → Bool) :
    (wordPred a i).eval v = (BoolFormula.wordPred b i).eval v := by
  rw [wordPred_correct, funext h]

private theorem axis_lower (a : Bool) (i : Fin w) :
    (axisInput (d := d) a i).lower = GridTiling.axisInput a i := by cases a <;> rfl

private theorem lowBit_lower {α : Type} {n : Nat} (bits : Fin n → UnboundedFormula α) :
    (lowBit bits).lower = GridTiling.lowBitFormula (fun i => (bits i).lower) := by cases n <;> rfl

private theorem inside_eval (T : Instance w d) (v : RecordBits w d) :
    (insideFormula T).eval v = (GridTiling.insideFormula T).eval v := by
  simp only [insideFormula, GridTiling.insideFormula, eval_both, BoolFormula.eval]
  rw [compare_eval rowInput GridTiling.rowInput (fun _ => rfl),
    compare_eval columnInput GridTiling.columnInput (fun _ => rfl)]

private theorem border_eval (a : Fin w → RecordFormula w d) (b : Fin w → GridTiling.RecordFormula w d)
    (h : ∀ i, (a i).lower = b i) (k : Nat) (v : RecordBits w d) :
    (borderFormula a k).eval v = (GridTiling.borderFormula b k).eval v := by
  simp only [borderFormula, GridTiling.borderFormula, eval_either, eval_neg, BoolFormula.eval, compare_eval a b h]

private theorem legal_eval (T : Instance w d) (tile : Fin d) (v : RecordBits w d) :
    (legalFormula T tile).eval v = (GridTiling.legalFormula T tile).eval v := by
  simp only [legalFormula, GridTiling.legalFormula, eval_both, eval_either, eval_neg, BoolFormula.implies,
    BoolFormula.eval, eval_literal, inside_eval, border_eval rowInput GridTiling.rowInput (fun _ => rfl),
    border_eval columnInput GridTiling.columnInput (fun _ => rfl)]

private theorem parity_eval (m : Matching) (v : RecordBits w d) :
    (parityFormula m).eval v = (GridTiling.matchedParityFormula m).eval v := by
  simp only [parityFormula, GridTiling.matchedParityFormula, eval_agree, BoolFormula.agree, BoolFormula.eval,
    eval_literal]
  rw [eval, lowBit_lower]
  simp only [axis_lower]

private theorem incoming_eval (T : Instance w d) (m : Matching) (v : RecordBits w d) :
    (incomingFormula T m).eval v = (GridTiling.incomingFormula T m).eval v := by
  simp only [incomingFormula, GridTiling.incomingFormula, eval_both, eval_neg, BoolFormula.eval, inside_eval,
    parity_eval, compare_eval _ _ (axis_lower m.1)]

private theorem outgoing_eval (T : Instance w d) (m : Matching) (v : RecordBits w d) :
    (outgoingFormula T m).eval v = (GridTiling.outgoingFormula T m).eval v := by
  simp only [outgoingFormula, GridTiling.outgoingFormula, eval_both, BoolFormula.eval, inside_eval, parity_eval,
    compare_eval _ _ (axis_lower m.1)]

private theorem keyAddress_eval (T : Instance w d) (m : Matching) (i : Fin (w + w)) (v : RecordBits w d) :
    (keyAddressFormula T m i).eval v = (GridTiling.keyAddressFormula T m i).eval v := by
  cases hm : m.1 <;> induction i using Fin.addCases <;>
    simp [-Fin.natAdd_eq_addNat, keyAddressFormula, GridTiling.keyAddressFormula, hm, incoming_eval,
      pred_eval rowInput GridTiling.rowInput (fun _ => rfl), pred_eval columnInput GridTiling.columnInput (fun _ => rfl)] <;>
    rfl

private theorem feature_eval (T : Instance w d) (f : Feature w) (v : RecordBits w d) :
    (featureFormula T f).eval v = (GridTiling.featureFormula T f).eval v := by
  rcases f with _ | ⟨m, _ | bit⟩
  · rfl
  · simp [featureFormula, GridTiling.featureFormula, BoolFormula.eval, incoming_eval, outgoing_eval]
  · exact keyAddress_eval T m bit v

private theorem check_eval (T : Instance w d) (tile : Fin d) (f : Check d) (v : RecordBits w d) :
    (checkFormula T tile f).eval v = (GridTiling.checkFormula T tile f).eval v := by
  rcases f with _ | ⟨m, a, b⟩
  · rfl
  · cases hp : permitted T m.1 a b <;>
      simp [checkFormula, GridTiling.checkFormula, hp, BoolFormula.eval, incoming_eval, outgoing_eval]

private theorem record_eval (T : Instance w d) (tile : Fin d) (v : RecordBits w d) :
    (recordFormula T tile).eval v = (GridTiling.recordFormula T tile).eval v := by
  apply Bool.eq_iff_iff.mpr
  simp only [recordFormula, GridTiling.recordFormula, eval_both, Bool.and_eq_true, eval_all,
    BoolFormula.eval, BoolFormula.eval_all, List.all_map, List.all_eq_true, List.mem_finRange, true_implies,
    Function.comp_apply, featureAgreement, checkAgreement, eval_agree, feature_eval, check_eval, BoolFormula.agree,
    eval_neg, eval_input, clockInput, GridTiling.clockInput, GridTiling.featureInput, GridTiling.checkInput]

theorem output_correct (T : Instance w d) (v : RecordBits w d) :
    (outputFormula T).eval v = compiledOutput T v := by
  rw [← GridTiling.outputFormula_correct]
  apply Bool.eq_iff_iff.mpr
  simp only [outputFormula, GridTiling.outputFormula, eval_any, eval_both, Bool.and_eq_true, legal_eval, record_eval,
    BoolFormula.eval_any, List.any_map, List.any_eq_true, List.mem_finRange, true_and, Function.comp_apply, BoolFormula.eval]

private theorem column_atom (i : Fin w) : (columnInput (d := d) i).size = 1 ∧ (columnInput (d := d) i).depth = 0 :=
  ⟨rfl, rfl⟩

private theorem row_atom (i : Fin w) : (rowInput (d := d) i).size = 1 ∧ (rowInput (d := d) i).depth = 0 :=
  ⟨rfl, rfl⟩

private theorem axis_atom (vertical : Bool) (i : Fin w) :
    (axisInput (d := d) vertical i).size = 1 ∧ (axisInput (d := d) vertical i).depth = 0 := by
  cases vertical
  · exact column_atom i
  · exact row_atom i

private theorem compare_bounds (a : Fin w → RecordFormula w d) (k : Nat)
    (ha : ∀ i, (a i).size = 1 ∧ (a i).depth = 0) :
    (wordLt a k).size ≤ comparisonSizeBound w ∧ (wordLt a k).depth ≤ 4 := by
  refine ⟨?_, wordLt_depth a k 0 (fun i => (ha i).2.le)⟩
  simpa [comparisonSizeBound, Nat.mul_comm] using wordLt_size a k 1 (fun i => (ha i).1.le)

private theorem inside_bounds (T : Instance w d) :
    (insideFormula T).size ≤ 1 + 2 * comparisonSizeBound w ∧ (insideFormula T).depth ≤ 5 := by
  obtain ⟨hs, hd⟩ := compare_bounds (rowInput (w := w) (d := d)) T.side row_atom
  obtain ⟨ht, he⟩ := compare_bounds (columnInput (w := w) (d := d)) T.side column_atom
  simp only [insideFormula, size_both, depth_both]
  omega

private theorem border_bounds (a : Fin w → RecordFormula w d) (k : Nat)
    (ha : ∀ i, (a i).size = 1 ∧ (a i).depth = 0) :
    (borderFormula a k).size ≤ 2 + 2 * comparisonSizeBound w ∧ (borderFormula a k).depth ≤ 6 := by
  obtain ⟨hs, hd⟩ := compare_bounds a 1 ha
  obtain ⟨ht, he⟩ := compare_bounds a (k - 1) ha
  simp only [borderFormula, size_either, size_neg, depth_either, depth_neg]
  omega

private theorem legal_bounds (T : Instance w d) (tile : Fin d) :
    (legalFormula T tile).size ≤ 10 + 6 * comparisonSizeBound w ∧ (legalFormula T tile).depth ≤ 10 := by
  obtain ⟨hsi, hdi⟩ := inside_bounds T
  obtain ⟨hsr, hdr⟩ := border_bounds (rowInput (d := d) (w := w)) T.side row_atom
  obtain ⟨hsc, hdc⟩ := border_bounds (columnInput (d := d) (w := w)) T.side column_atom
  simp only [legalFormula, size_both, size_either, size_neg, size_literal, depth_both, depth_either, depth_neg,
    depth_literal]
  omega

private theorem parity_bounds (m : Matching) :
    (parityFormula (w := w) (d := d) m).size ≤ 9 ∧ (parityFormula (w := w) (d := d) m).depth ≤ 3 := by
  have low : (lowBit (axisInput (w := w) (d := d) m.1)).size = 1 ∧
      (lowBit (axisInput (w := w) (d := d) m.1)).depth = 0 := by
    cases w with
    | zero => exact ⟨rfl, rfl⟩
    | succ n => exact axis_atom m.1 (Fin.last n)
  unfold parityFormula
  constructor
  · rw [size_agree, low.1, size_literal]
  · refine (depth_agree_le _ _).trans ?_
    rw [low.2, depth_literal]
    decide

private theorem incoming_bounds (T : Instance w d) (m : Matching) :
    (incomingFormula T m).size ≤ 16 + 3 * comparisonSizeBound w ∧ (incomingFormula T m).depth ≤ 7 := by
  obtain ⟨hsi, hdi⟩ := inside_bounds T
  obtain ⟨hsp, hdp⟩ := parity_bounds (w := w) (d := d) m
  obtain ⟨hsa, hda⟩ := compare_bounds (axisInput (w := w) (d := d) m.1) 1 (axis_atom m.1)
  simp only [incomingFormula, size_both, size_neg, depth_both, depth_neg]
  omega

private theorem outgoing_bounds (T : Instance w d) (m : Matching) :
    (outgoingFormula T m).size ≤ 16 + 3 * comparisonSizeBound w ∧ (outgoingFormula T m).depth ≤ 6 := by
  obtain ⟨hsi, hdi⟩ := inside_bounds T
  obtain ⟨hsp, hdp⟩ := parity_bounds (w := w) (d := d) m
  obtain ⟨hsa, hda⟩ := compare_bounds (axisInput (w := w) (d := d) m.1) (T.side - 1) (axis_atom m.1)
  simp only [outgoingFormula, size_both, depth_both]
  omega

private theorem adjust_bounds (T : Instance w d) (m : Matching) (a : Fin w → RecordFormula w d)
    (ha : ∀ j, (a j).size = 1 ∧ (a j).depth = 0) (i : Fin w) :
    let p := select (incomingFormula T m) (wordPred a i) (a i)
    p.size ≤ fieldSizeBound w ∧ p.depth ≤ 10 := by
  obtain ⟨hsi, hdi⟩ := incoming_bounds T m
  have hs := wordPred_size a i 1 (fun j => (ha j).1.le)
  have hd := wordPred_depth a i 0 (fun j => (ha j).2.le)
  constructor
  · rw [size_select, (ha i).1]
    unfold fieldSizeBound
    omega
  · refine (depth_select_le _ _ _).trans ?_
    rw [(ha i).2]
    omega

private theorem keyAddress_bounds (T : Instance w d) (m : Matching) (i : Fin (w + w)) :
    (keyAddressFormula T m i).size ≤ fieldSizeBound w ∧ (keyAddressFormula T m i).depth ≤ 10 := by
  cases hm : m.1 with
  | false =>
    induction i using Fin.addCases with
    | left i => simp [keyAddressFormula, hm, (row_atom (d := d) i).1, (row_atom (d := d) i).2, fieldSizeBound]; omega
    | right i => simpa [-Fin.natAdd_eq_addNat, keyAddressFormula, hm] using adjust_bounds T m columnInput column_atom i
  | true =>
    induction i using Fin.addCases with
    | left i => simpa [keyAddressFormula, hm] using adjust_bounds T m rowInput row_atom i
    | right i =>
      simp [-Fin.natAdd_eq_addNat, keyAddressFormula, hm, (column_atom (d := d) i).1,
        (column_atom (d := d) i).2, fieldSizeBound]; omega

private theorem feature_bounds (T : Instance w d) (f : Feature w) :
    (featureFormula T f).size ≤ fieldSizeBound w ∧ (featureFormula T f).depth ≤ 10 := by
  rcases f with _ | ⟨m, _ | i⟩
  · change (1 ≤ fieldSizeBound w) ∧ 0 ≤ 10
    unfold fieldSizeBound
    omega
  · obtain ⟨hsi, hdi⟩ := incoming_bounds T m
    obtain ⟨hso, hdo⟩ := outgoing_bounds T m
    simp only [featureFormula, fieldSizeBound, size_either, depth_either]
    omega
  · exact keyAddress_bounds T m i

private theorem check_bounds (T : Instance w d) (tile : Fin d) (f : Check d) :
    (checkFormula T tile f).size ≤ fieldSizeBound w ∧ (checkFormula T tile f).depth ≤ 10 := by
  rcases f with _ | ⟨m, a, b⟩
  · change (1 ≤ fieldSizeBound w) ∧ 0 ≤ 10
    unfold fieldSizeBound
    omega
  · obtain ⟨hsi, hdi⟩ := incoming_bounds T m
    obtain ⟨hso, hdo⟩ := outgoing_bounds T m
    by_cases hp : permitted T m.1 a b = true
    · simp only [checkFormula, ite_eq_left hp, size_literal, depth_literal, fieldSizeBound]
      omega
    · simp only [checkFormula, ite_eq_right hp, size_either, size_both, size_literal, depth_either, depth_both,
        depth_literal, fieldSizeBound]
      omega

private theorem agreement_bounds (u : Fin (queryCount w d)) (q : RecordFormula w d)
    (hs : q.size ≤ fieldSizeBound w) (hd : q.depth ≤ 10) :
    (agree (.input u) q).size ≤ 7 + 2 * fieldSizeBound w ∧ (agree (.input u) q).depth ≤ 13 := by
  constructor
  · rw [size_agree]
    change 5 + 2 * 1 + 2 * q.size ≤ _
    omega
  · refine (depth_agree_le _ _).trans ?_
    change 3 + max 0 q.depth ≤ _
    omega

private theorem record_bounds (T : Instance w d) (tile : Fin d) :
    (recordFormula T tile).size ≤ 6 + queryCount w d * (7 + 2 * fieldSizeBound w) ∧
    (recordFormula T tile).depth ≤ 16 := by
  have hf (i : Fin (Fintype.card (Feature w))) :
      (featureAgreement T i).size ≤ 7 + 2 * fieldSizeBound w ∧ (featureAgreement T i).depth ≤ 13 :=
    let h := feature_bounds T ((standardLayout w d).feature.symm i)
    agreement_bounds _ _ h.1 h.2
  have hc (i : Fin (Fintype.card (Check d))) :
      (checkAgreement T tile i).size ≤ 7 + 2 * fieldSizeBound w ∧ (checkAgreement T tile i).depth ≤ 13 :=
    let h := check_bounds T tile ((standardLayout w d).check.symm i)
    agreement_bounds _ _ h.1 h.2
  have hs := size_all_le (featureAgreement T) _ (fun j => (hf j).1)
  have ht := size_all_le (checkAgreement T tile) _ (fun j => (hc j).1)
  have hd := depth_all_le (featureAgreement T) 13 (fun j => (hf j).2)
  have he := depth_all_le (checkAgreement T tile) 13 (fun j => (hc j).2)
  have hn : Fintype.card (Feature w) + Fintype.card (Check d) ≤ queryCount w d := Nat.le_add_left _ _
  have hmul := Nat.mul_le_mul_right (7 + 2 * fieldSizeBound w) hn
  rw [Nat.add_mul] at hmul
  simp only [recordFormula, clockInput, size_both, size_neg, size_input, depth_both, depth_neg, depth_input]
  omega

theorem output_bounds (T : Instance w d) :
    (outputFormula T).size ≤ outputSizeBound w d ∧ (outputFormula T).depth ≤ 18 := by
  unfold outputFormula outputSizeBound
  constructor
  · apply size_any_le
    intro tile
    have hl := (legal_bounds T tile).1
    have hr := (record_bounds T tile).1
    rw [size_both]
    omega
  · apply depth_any_le _ 17
    intro tile
    have hl := (legal_bounds T tile).2
    have hr := (record_bounds T tile).2
    rw [depth_both]
    omega

theorem output_rank_thresholds (T : Instance w d) :
    let G := (compileSigns (standardLayout w d)).graph
    let out := fun v => (outputFormula T).eval v
    let k := 2 * (T.side * T.side)
    (RankAtLeast G out (topSystem (queryCount w d)) k ↔ FullTiling T) ∧
    (RankAtLeast (FinalOutput.graph G) FinalOutput.out (FinalOutput.actual out) k ↔ FullTiling T) := by
  dsimp only
  rw [show (fun v => (outputFormula T).eval v) = compiledOutput T from funext (output_correct T)]
  exact compiled_thresholds T

end NPOracle.GridTiling.Shallow
