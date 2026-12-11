import Theoretical.Hierarchy.Field.ResidueQueryTemplateModel
import Theoretical.Machines.Core.QueryTemplateTM
import Theoretical.Hierarchy.Field.BinaryResidueCircuit

namespace NPOracle.BinaryResidue

open BinaryIrreducible LocalArithmetization LocalArithmetization.CoordinateCircuit
open ThresholdEncoding (encodeFormula unary)

private abbrev render {h : Nat} (history : List (Coefficients h)) (slots : List (QuerySlot h)) : List Bool :=
  slots.map (slotValue history)

private theorem fill_query_slots {h : Nat} (history : List (Coefficients h)) (slots : List (QuerySlot h)) :
    QueryTemplateTM.fill (slots.map slotStatus) (slots.filterMap (slotComparison history)) = some (render history slots) := by
  induction slots with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [List.filterMap_cons, slotStatus, slotComparison, QueryTemplateTM.fill, slotValue, ih]

private theorem render_fixed {h : Nat} (history : List (Coefficients h)) (bits : List Bool) :
    render history (fixedWord bits) = bits := by
  simp [fixedWord, List.map_map, Function.comp_def, slotValue]

private theorem render_group {h : Nat} (history : List (Coefficients h)) (any : Bool)
    (children : List (List (QuerySlot h))) :
    render history (groupTemplate any children) =
      [true, false, any] ++ unary children.length ++ children.flatMap (render history) := by
  have hforest : render history children.flatten = children.flatMap (render history) := by
    induction children with
    | nil => rfl
    | cons a rest ih =>
      change (a ++ rest.flatten).map (slotValue history) = _
      rw [List.map_append, List.flatMap_cons, show rest.flatten.map (slotValue history) = rest.flatMap (render history) from ih]
  unfold groupTemplate
  change List.map (slotValue history) (_ ++ _) = _
  rw [List.map_append]
  change render history (fixedWord _) ++ render history children.flatten = _
  rw [render_fixed, hforest]

private theorem render_both {h n : Nat} (history : List (Coefficients h)) (a b : List (QuerySlot h))
    (p q : UnboundedFormula (Fin n)) (ha : render history a = encodeFormula p) (hb : render history b = encodeFormula q) :
    render history (bothTemplate a b) = encodeFormula (UnboundedFormula.both p q) := by
  rw [bothTemplate, render_group]
  simp [ha, hb, encodeFormula, UnboundedFormula.both, List.finRange_succ]

private theorem render_all {h n k : Nat} (history : List (Coefficients h))
    (children : Fin k → List (QuerySlot h)) (p : Fin k → UnboundedFormula (Fin n))
    (he : ∀ i, render history (children i) = encodeFormula (p i)) :
    render history (groupTemplate false (List.ofFn children)) = encodeFormula (.all p) := by
  rw [render_group, encodeFormula, List.length_ofFn, List.ofFn_eq_map, List.flatMap_map]
  simp only [he]

private theorem render_any_list {h n : Nat} {A : Type} (history : List (Coefficients h)) (keys : List A)
    (children : A → List (QuerySlot h)) (p : A → UnboundedFormula (Fin n))
    (he : ∀ x, render history (children x) = encodeFormula (p x)) :
    render history (groupTemplate true (keys.map children)) = encodeFormula (anyList (keys.map p)) := by
  have hget : (List.finRange (keys.map p).length).map (fun i => (keys.map p)[i.val]) = keys.map p := by
    rw [← List.ofFn_eq_map, List.ofFn_getElem]
  have hforest : (List.finRange (keys.map p).length).flatMap (fun i => encodeFormula (keys.map p)[i.val]) =
      (keys.map p).flatMap encodeFormula := by
    calc
      _ = ((List.finRange (keys.map p).length).map (fun i => (keys.map p)[i.val])).flatMap encodeFormula :=
        (List.flatMap_map _ _ _).symm
      _ = _ := congrArg (fun fs => fs.flatMap encodeFormula) hget
  rw [render_group, anyList, encodeFormula, hforest, List.flatMap_map, List.flatMap_map]
  simp only [List.length_map, he]

private theorem render_input_slot {h : Nat} (w gates : Nat) (history : List (Coefficients h))
    (index : Nat) (x : Coefficients h) : render history (inputTemplate w gates history.length index x) =
      encodeFormula (residueInputEquals (w := w) (gates := gates) history index x) := by
  by_cases hi : index < history.length
  · rw [inputTemplate, ite_eq_left hi, residueInputEquals, List.getElem?_eq_getElem hi]
    simp [slotValue, List.getElem?_eq_getElem hi, encodeFormula]
  · rw [inputTemplate, ite_eq_right hi, render_fixed]
    rw [residueInputEquals, residueInputEquals, List.getElem?_eq_none (Nat.not_lt.mp hi),
      List.getElem?_eq_none (by simpa using Nat.not_lt.mp hi), List.length_replicate]

private theorem render_row_term {h : Nat} (w : Nat) (modulus : Coefficients h) (history : List (Coefficients h))
    (c : Constraint) {gates : Nat} (j : Fin gates) (previous : Coefficients h) (args : Fin c.arity → Coefficients h) :
    render history (rowTermTemplate w modulus history.length c j previous args) =
      encodeFormula (residueRowTerm (w := w) modulus history c j previous args) := by
  rw [rowTermTemplate, residueRowTerm]
  apply render_both
  · exact render_all _ _ _ (fun i => render_input_slot w gates history (c.wire i) (args i))
  · exact render_both _ _ _ _ _ (render_fixed _ _) (render_fixed _ _)

private theorem render_row {h : Nat} (w : Nat) (modulus : Coefficients h) (history : List (Coefficients h))
    (c : Constraint) {gates : Nat} (j : Fin gates) :
    render history (rowTemplate w modulus history.length c j) =
      encodeFormula (residueRowFormula (w := w) modulus history c j) := by
  let keys := (coefficientVectors h).flatMap fun previous =>
    (tuples (coefficientVectors h) c.arity).map fun args => (previous, args)
  let tgen := fun key : Coefficients h × (Fin c.arity → Coefficients h) =>
    rowTermTemplate w modulus history.length c j key.1 key.2
  let pgen := fun key : Coefficients h × (Fin c.arity → Coefficients h) =>
    residueRowTerm (w := w) modulus history c j key.1 key.2
  have ht : keys.map tgen = (coefficientVectors h).flatMap fun previous =>
      (tuples (coefficientVectors h) c.arity).map fun args => rowTermTemplate w modulus history.length c j previous args := by
    simp [keys, tgen, List.map_flatMap, List.map_map, Function.comp_def]
  have hp : keys.map pgen = (coefficientVectors h).flatMap fun previous =>
      (tuples (coefficientVectors h) c.arity).map fun args => residueRowTerm (w := w) modulus history c j previous args := by
    simp [keys, pgen, List.map_flatMap, List.map_map, Function.comp_def]
  rw [rowTemplate, residueRowFormula, ← ht, ← hp]
  exact render_any_list history keys tgen pgen (fun key => render_row_term _ _ _ _ _ _ _)

private theorem encode_circuit_single {n : Nat} (formula : UnboundedFormula (Fin n)) :
    ActualRankEncoding.encodeCircuit (BooleanCircuit.ofFormula formula) = unary 1 ++ unary n ++ encodeFormula formula := by
  simp [ActualRankEncoding.encodeCircuit, ActualRankEncoding.encodeFields, BooleanCircuit.ofFormula, List.finRange_succ]

/-- Filling the static query template with its prefix comparisons writes
exactly the raw circuit word of the executable residue compiler. -/
theorem fill_residue_query_template {h : Nat} (w : Nat) (modulus : Coefficients h) (coord : Fin h)
    (cs : List Constraint) (history : List (Coefficients h)) :
    let slots := residueQueryTemplate w modulus coord cs history.length
    QueryTemplateTM.fill (slots.map slotStatus) (slots.filterMap (slotComparison history)) =
      some (ActualRankEncoding.encodeCircuit (compileResidue w modulus coord cs history)) := by
  dsimp only
  rw [fill_query_slots]
  apply congrArg some
  unfold residueQueryTemplate
  change List.map (slotValue history) (_ ++ _) = _
  rw [List.map_append]
  change render history (fixedWord _) ++ render history (bothTemplate _ _) = _
  rw [render_fixed, compileResidue, encode_circuit_single]
  congr 1
  apply render_both
  · exact render_fixed _ _
  · apply render_both
    · exact render_all _ _ _ (fun j => render_row w modulus history cs[j.val] j)
    · exact render_fixed _ _

/-- Starting with a template and the prefix comparison bits, the finite
TM₂ emits the actual serialized parity query. -/
theorem residue_query_template_tm_clock {h : Nat} (w : Nat) (modulus : Coefficients h) (coord : Fin h)
    (cs : List Constraint) (history : List (Coefficients h)) :
    let slots := residueQueryTemplate w modulus coord cs history.length
    let word := ActualRankEncoding.encodeCircuit (compileResidue w modulus coord cs history)
    Nonempty (StateTransition.EvalsToInTime QueryTemplateTM.machine.step
      (QueryTemplateTM.start (slots.map slotStatus) (slots.filterMap (slotComparison history)))
      (some (QueryTemplateTM.final word)) (2 * word.length + 2)) := by
  dsimp only
  have h := fill_residue_query_template w modulus coord cs history
  have hr := QueryTemplateTM.run_fill _ _ _ h
  simpa only [← QueryTemplateTM.fill_length _ _ _ h] using hr

end NPOracle.BinaryResidue
