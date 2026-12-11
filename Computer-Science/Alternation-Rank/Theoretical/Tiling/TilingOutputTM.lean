import Theoretical.Tiling.TilingOutputTMModel
import Theoretical.Tiling.TilingFormulaEncoding

namespace NPOracle.GridTiling.TilingOutputTM

open Turing StateTransition ThresholdEncoding

private abbrev step : Cfg → Option Cfg := TM2.step instructions
private abbrev RunsIn (start finish : Cfg) (time : Nat) : Prop := Nonempty (EvalsToInTime step start (some finish) time)

private theorem one {x y : Cfg} (h : step x = some y) : RunsIn x y 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem thenRun {x y z : Cfg} {p q : Nat} (h : RunsIn x y p) (k : RunsIn y z q) :
    RunsIn x z (p + q) := by
  obtain ⟨h⟩ := h
  obtain ⟨k⟩ := k
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans step p q x y (some z) h k⟩

private def fieldTape (s : Tapes) (f : Field) (word : List Bool) : Tapes :=
  { s with fields := Function.update s.fields f word }

private def afterField (f : Field) (s : Tapes) : Cfg :=
  match f with
  | .signs => ready .outputWire { s with reversed := false :: true :: s.reversed }
  | .formula => ready (.stream .threshold) s
  | .threshold => ready .reverse s

local macro "output_step" : tactic =>
  `(tactic| simp [step, ready, config, instructions, clear, jump, emit, Field.next, afterField, fieldTape,
    TM2.step, TM2.stepAux, Function.update] <;> congr <;>
    funext k <;> cases k with | field f => cases f <;> rfl | _ => rfl)

private theorem query_bit (s : Tapes) :
    step (ready .queries { s with queries := () :: s.queries }) =
      some (ready .queries { s with outputWire := () :: s.outputWire, reversed := true :: s.reversed }) := by
  output_step

private theorem query_end (s : Tapes) :
    step (ready .queries { s with queries := [] }) =
      some (ready (.stream .signs) { s with queries := [], reversed := false :: s.reversed }) := by output_step

private theorem replicate_cons_right {α : Type} (n : Nat) (b : α) (tail : List α) :
    List.replicate n b ++ b :: tail = b :: (List.replicate n b ++ tail) := by
  rw [← show [b] ++ tail = b :: tail by rfl, ← List.append_assoc, ← List.replicate_succ',
    List.replicate_succ, List.cons_append]

private theorem unary_reverse (n : Nat) : (unary n).reverse = false :: List.replicate n true := by
  simp [unary, List.reverse_append]

private theorem run_queries (n : Nat) (s : Tapes) :
    RunsIn (ready .queries { s with queries := List.replicate n () }) (ready (.stream .signs)
      { s with
        queries := [], outputWire := List.replicate n () ++ s.outputWire,
        reversed := (unary n).reverse ++ s.reversed }) (n + 1) := by
  induction n generalizing s with
  | zero => exact one (query_end s)
  | succ n ih =>
    have front := one (query_bit { s with queries := List.replicate n () })
    have rest := ih { s with outputWire := () :: s.outputWire, reversed := true :: s.reversed }
    simpa only [unary_reverse, List.replicate_succ, List.cons_append, replicate_cons_right,
      Nat.add_comm 1 (n + 1)] using! thenRun front rest

private theorem output_wire_bit (s : Tapes) :
    step (ready .outputWire { s with outputWire := () :: s.outputWire }) =
      some (ready .outputWire { s with reversed := true :: s.reversed }) := by output_step

private theorem output_wire_end (s : Tapes) :
    step (ready .outputWire { s with outputWire := [] }) =
      some (ready (.stream .formula) { s with outputWire := [], reversed := false :: s.reversed }) := by output_step

private theorem run_wire (n : Nat) (s : Tapes) :
    RunsIn (ready .outputWire { s with outputWire := List.replicate n () })
      (ready (.stream .formula) { s with outputWire := [], reversed := (unary n).reverse ++ s.reversed }) (n + 1) := by
  induction n generalizing s with
  | zero => exact one (output_wire_end s)
  | succ n ih =>
    have front := one (output_wire_bit { s with outputWire := List.replicate n () })
    have rest := ih { s with reversed := true :: s.reversed }
    simpa only [unary_reverse, List.replicate_succ, List.cons_append, replicate_cons_right,
      Nat.add_comm 1 (n + 1)] using! thenRun front rest

private theorem stream_bit (f : Field) (b : Bool) (tail : List Bool) (s : Tapes) :
    step (ready (.stream f) (fieldTape s f (b :: tail))) =
      some (ready (.stream f) (fieldTape { s with reversed := b :: s.reversed } f tail)) := by
  cases f <;> output_step

private theorem stream_end (f : Field) (s : Tapes) :
    step (ready (.stream f) (fieldTape s f [])) = some (afterField f (fieldTape s f [])) := by
  cases f <;> output_step

private theorem run_field (f : Field) (word : List Bool) (s : Tapes) :
    RunsIn (ready (.stream f) (fieldTape s f word))
      (afterField f (fieldTape { s with reversed := word.reverse ++ s.reversed } f [])) (word.length + 1) := by
  induction word generalizing s with
  | nil => exact one (stream_end f s)
  | cons b word ih =>
    simpa only [List.reverse_cons, List.length_cons, List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (word.length + 1)] using! thenRun (one (stream_bit f b word s)) (ih { s with reversed := b :: s.reversed })

private theorem reverse_bit (b : Bool) (s : Tapes) :
    step (ready .reverse { s with reversed := b :: s.reversed }) =
      some (ready .reverse { s with output := b :: s.output }) := by output_step

private theorem reverse_end (s : Tapes) :
    step (ready .reverse { s with reversed := [] }) = some (config none clear { s with reversed := [] }) := by output_step

private theorem reverse_bits (word : List Bool) (s : Tapes) :
    RunsIn (ready .reverse { s with reversed := word })
      (config none clear { s with reversed := [], output := word.reverse ++ s.output }) (word.length + 1) := by
  induction word generalizing s with
  | nil => exact one (reverse_end s)
  | cons b word ih =>
    simpa only [List.reverse_cons, List.length_cons, List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (word.length + 1)] using!
      thenRun (one (reverse_bit b { s with reversed := word })) (ih { s with output := b :: s.output })

theorem run_output (q : Nat) (signs formula threshold : List Bool) :
    Nonempty (EvalsToInTime machine.step (start q signs formula threshold)
      (some (final q signs formula threshold)) (timeBound q signs formula threshold)) ∧
      machine.step (final q signs formula threshold) = none := by
  let base : Tapes := { fields := fun f => match f with
    | .signs => signs | .formula => formula | .threshold => threshold }
  let afterQueries : Tapes := { base with outputWire := List.replicate q (), reversed := (unary q).reverse }
  let afterSigns := fieldTape { afterQueries with reversed := (unary 1).reverse ++ (signs.reverse ++ afterQueries.reversed) } .signs []
  let afterWire : Tapes := { afterSigns with outputWire := [], reversed := (unary q).reverse ++ afterSigns.reversed }
  let afterFormula := fieldTape { afterWire with reversed := formula.reverse ++ afterWire.reversed } .formula []
  have first : RunsIn (start q signs formula threshold) (ready (.stream .signs) afterQueries) (q + 1) := by
    simpa only [start, afterQueries, base, List.append_nil] using! run_queries q base
  have second : RunsIn (ready (.stream .signs) afterQueries) (ready .outputWire afterSigns) (signs.length + 1) := by
    have orig : fieldTape afterQueries .signs signs = afterQueries := by
      unfold fieldTape
      rw [show signs = afterQueries.fields .signs from rfl, Function.update_eq_self]
    have run := run_field .signs signs afterQueries
    rw [orig] at run
    exact run
  have third : RunsIn (ready .outputWire afterSigns) (ready (.stream .formula) afterWire) (q + 1) := by
    exact run_wire q afterSigns
  have fourth : RunsIn (ready (.stream .formula) afterWire) (ready (.stream .threshold) afterFormula) (formula.length + 1) := by
    have orig : fieldTape afterWire .formula formula = afterWire := by
      unfold fieldTape
      rw [show formula = afterWire.fields .formula from rfl, Function.update_eq_self]
    have run := run_field .formula formula afterWire
    rw [orig] at run
    exact run
  have fifth : RunsIn (ready (.stream .threshold) afterFormula)
      (ready .reverse { reversed := (packed q signs formula threshold).reverse }) (threshold.length + 1) := by
    have orig : fieldTape afterFormula .threshold threshold = afterFormula := by
      unfold fieldTape
      rw [show threshold = afterFormula.fields .threshold from rfl, Function.update_eq_self]
    have run := run_field .threshold threshold afterFormula
    rw [orig] at run
    have cleared : (fieldTape afterFormula .threshold []).fields = fun _ => [] := by
      funext f
      cases f <;> rfl
    have back : threshold.reverse ++ afterFormula.reversed = (packed q signs formula threshold).reverse := by
      simp only [packed, afterFormula, afterWire, afterSigns, afterQueries, fieldTape, List.reverse_append, List.append_assoc]
    change RunsIn _ (ready .reverse { (fieldTape afterFormula .threshold []) with reversed := threshold.reverse ++ afterFormula.reversed }) _ at run
    rw [back] at run
    have cleaned : { (fieldTape afterFormula .threshold []) with reversed := (packed q signs formula threshold).reverse } =
        ({ reversed := (packed q signs formula threshold).reverse } : Tapes) := by
      change ({
        fields := (fieldTape afterFormula .threshold []).fields
        reversed := (packed q signs formula threshold).reverse } : Tapes) = _
      rw [cleared]
    rw [cleaned] at run
    exact run
  have last := reverse_bits (packed q signs formula threshold).reverse {}
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at last
  have run := thenRun first (thenRun second (thenRun third (thenRun fourth (thenRun fifth last))))
  have clock : q + 1 + (signs.length + 1 + (q + 1 + (formula.length + 1 + (threshold.length + 1 +
      ((packed q signs formula threshold).length + 1))))) = timeBound q signs formula threshold := by
    simp only [timeBound, packed, List.length_append, unary_length]
    omega
  rw [clock] at run
  exact ⟨run, rfl⟩

theorem run_tiling_output {w d : Nat} (T : Instance w d) :
    let q := queryCount w d
    let signs := TilingSignWord.planes (TilingSignWord.roles w d)
    let formula := TilingFormulaEncoding.formula T
    let threshold := encodeNat (2 * (T.side * T.side))
    Nonempty (EvalsToInTime machine.step (start q signs formula threshold) (some (final q signs formula threshold))
      (2 * (encodeGlobalTiling T).length + 2)) ∧
      machine.step (final q signs formula threshold) = none ∧
      (final q signs formula threshold).stk .output = encodeGlobalTiling T := by
  have exactEncoding : encodeGlobalTiling T = packed (queryCount w d) (TilingSignWord.planes (TilingSignWord.roles w d))
      (TilingFormulaEncoding.formula T) (encodeNat (2 * (T.side * T.side))) := by
    rw [TilingFormulaEncoding.encode_reduction_fields]
    simp only [packed, TilingFormulaEncoding.circuit, List.append_assoc]
  rw [exactEncoding]
  obtain ⟨run, halt⟩ := run_output (queryCount w d) (TilingSignWord.planes (TilingSignWord.roles w d))
    (TilingFormulaEncoding.formula T) (encodeNat (2 * (T.side * T.side)))
  exact ⟨run, halt, rfl⟩

end NPOracle.GridTiling.TilingOutputTM
