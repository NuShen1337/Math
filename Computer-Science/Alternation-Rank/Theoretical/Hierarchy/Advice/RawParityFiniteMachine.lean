import Theoretical.Machines.Core.TM2TransitionFormulaModel
import Theoretical.Hierarchy.Advice.RawParityWitnessVerifierTMModel

namespace NPOracle.BoundedTM2

@[instance_reducible]
def Enumeration.mapSurjective {A B : Type} [Enumeration A] (f : A → B) (h : Function.Surjective f) : Enumeration B where
  entries := (Enumeration.entries (A := A)).map f
  complete b := by
    obtain ⟨a, rfl⟩ := h b
    exact List.mem_map.mpr ⟨a, Enumeration.complete _, rfl⟩

instance : Enumeration Bool := ⟨[false, true], by intro x; cases x <;> simp⟩
instance : Enumeration Unit := ⟨[()], by intro x; cases x; simp⟩

end NPOracle.BoundedTM2

namespace NPOracle.RawParityWitnessVerifierTM

open BoundedTM2

deriving instance DecidableEq for CircuitEvalTM.Register, FormulaCompilerTM.Register,
  RawCircuitTM.Register, Register

instance : Enumeration CircuitEvalTM.Token :=
  ⟨[.zero, .one, .read, .skip, .endIndex, .neg, .conj, .disj, .xor, .save, .dropWire], by intro t; cases t <;> simp⟩

instance : Enumeration FormulaCompilerTM.Task :=
  ⟨[.negate, .argument false, .argument true, .neutral false, .neutral true, .gate, .saveGate, .readOutput, .finishCircuit],
    by intro t; cases t <;> simp⟩

instance : Enumeration FormulaCompilerTM.Operator :=
  ⟨[.boundary, .reduce false, .reduce true], by intro op; cases op <;> simp⟩

instance : Enumeration FormulaCompilerTM.Stack :=
  ⟨[.source, .code, .pending, .operators, .width, .scratch, .outputIndex, .program], by intro k; cases k <;> simp⟩

instance : Enumeration FormulaCompilerTM.Label :=
  ⟨[.readWidth, .parse, .resume, .arity false, .arity true, .reduce, .index, .skipWidth, .restoreWidth,
    .countGates, .readOutputIndex, .restoreOutputIndex, .reverseCode],
    by intro l; cases l <;> simp⟩

instance : Enumeration CircuitEvalTM.Label := ⟨[.dispatch, .lookup, .restore], by intro l; cases l <;> simp⟩

instance : Enumeration RawCircuitTM.Stack :=
  ⟨(Enumeration.entries (A := FormulaCompilerTM.Stack)).map .compiler ++ [.wires, .results, .displaced],
    by intro k; cases k <;> simp [Enumeration.complete]⟩

instance : Enumeration RawCircuitTM.Label :=
  ⟨(Enumeration.entries (A := FormulaCompilerTM.Label)).map .compile ++
      (Enumeration.entries (A := CircuitEvalTM.Label)).map .evaluate ++
        [.handoff, .inputWidth, .inputBits, .restoreWidth, .cleanupWires, .cleanupWidth],
    by intro l; cases l <;> simp [Enumeration.complete]⟩

instance : Enumeration RawParityWitnessInputTM.Stack := ⟨[.word, .witness, .reversed, .count], by intro k; cases k <;> simp⟩

instance : Enumeration RawParityWitnessInputTM.Label := ⟨[.arity, .prefix, .body, .restore], by intro l; cases l <;> simp⟩

instance : Enumeration Stack :=
  ⟨(Enumeration.entries (A := RawParityWitnessInputTM.Stack)).map .prepare ++
    (Enumeration.entries (A := RawCircuitTM.Stack)).map .evaluate, by intro k; cases k <;> simp [Enumeration.complete]⟩

instance : Enumeration Label :=
  ⟨(Enumeration.entries (A := RawParityWitnessInputTM.Label)).map .prepare ++
    (Enumeration.entries (A := RawCircuitTM.Label)).map .evaluate ++ [.prepared, .checked, .padding],
    by intro l; cases l <;> simp [Enumeration.complete]⟩

instance : Enumeration CircuitEvalTM.Register :=
  Enumeration.mapSurjective (fun t : Option CircuitEvalTM.Token × Option Bool × Bool => ⟨t.1, t.2.1, t.2.2⟩)
    (by rintro ⟨command, moved, saved⟩; exact ⟨(command, moved, saved), rfl⟩)

instance : Enumeration FormulaCompilerTM.Register :=
  Enumeration.mapSurjective
    (fun t : Option Bool × Option FormulaCompilerTM.Task × Option FormulaCompilerTM.Operator ×
        Option CircuitEvalTM.Token × Bool × Bool => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩)
    (by rintro ⟨bit, task, op, token, present, accepted⟩; exact ⟨(bit, task, op, token, present, accepted), rfl⟩)

instance : Enumeration RawCircuitTM.Register :=
  Enumeration.mapSurjective
    (fun t : FormulaCompilerTM.Register × CircuitEvalTM.Register × Option Bool × Bool => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩)
    (by rintro ⟨compiler, evaluator, bit, present⟩; exact ⟨(compiler, evaluator, bit, present), rfl⟩)

instance : Enumeration RawParityWitnessInputTM.Register :=
  Enumeration.mapSurjective (fun t : Option Bool × Bool × Bool => ⟨t.1, t.2.1, t.2.2⟩)
    (by rintro ⟨bit, present, valid⟩; exact ⟨(bit, present, valid), rfl⟩)

instance : Enumeration Register :=
  Enumeration.mapSurjective
    (fun t : RawParityWitnessInputTM.Register × RawCircuitTM.Register × Option Bool × Bool => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩)
    (by rintro ⟨prep, eval, bit, answer⟩; exact ⟨(prep, eval, bit, answer), rfl⟩)

instance alphabetEnumeration (k : Stack) : Enumeration (Alphabet k) := by
  cases k with
  | prepare k =>
    cases k with
    | count => exact inferInstanceAs (Enumeration Unit)
    | _ => exact inferInstanceAs (Enumeration Bool)
  | evaluate k =>
    cases k with
    | compiler k =>
      cases k with
      | source => exact inferInstanceAs (Enumeration Bool)
      | code | program => exact inferInstanceAs (Enumeration CircuitEvalTM.Token)
      | pending => exact inferInstanceAs (Enumeration FormulaCompilerTM.Task)
      | operators => exact inferInstanceAs (Enumeration FormulaCompilerTM.Operator)
      | _ => exact inferInstanceAs (Enumeration Unit)
    | _ => exact inferInstanceAs (Enumeration Bool)

instance alphabetDecidableEq (k : Stack) : DecidableEq (Alphabet k) := by
  cases k with
  | prepare k =>
    cases k with
    | count => exact inferInstanceAs (DecidableEq Unit)
    | _ => exact inferInstanceAs (DecidableEq Bool)
  | evaluate k =>
    cases k with
    | compiler k =>
      cases k with
      | source => exact inferInstanceAs (DecidableEq Bool)
      | code | program => exact inferInstanceAs (DecidableEq CircuitEvalTM.Token)
      | pending => exact inferInstanceAs (DecidableEq FormulaCompilerTM.Task)
      | operators => exact inferInstanceAs (DecidableEq FormulaCompilerTM.Operator)
      | _ => exact inferInstanceAs (DecidableEq Unit)
    | _ => exact inferInstanceAs (DecidableEq Bool)

end NPOracle.RawParityWitnessVerifierTM
