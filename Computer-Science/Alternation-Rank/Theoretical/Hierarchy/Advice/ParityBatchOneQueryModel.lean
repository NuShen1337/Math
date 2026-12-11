import Theoretical.Hierarchy.Advice.AdaptiveParityBitsModel
import Theoretical.Hierarchy.Advice.RawParityCircuitCheckerModel
import Theoretical.Hierarchy.Field.ResidueInterpolationTMModel
import Mathlib.Algebra.BigOperators.Fin

namespace NPOracle.ParityBatchOneQuery

open AdaptiveParityFlatten LocalArithmetization.CoordinateCircuit

abbrev Batch (q : Nat) := Fin q → CircuitQuery

def traceWidth {q : Nat} (batch : Batch q) (i : Fin q) : Nat := (batch i).1 + (batch i).2.gateCount

def validTraceFormula {n : Nat} (circuit : BooleanCircuit n) : UnboundedFormula (Fin (n + circuit.gateCount)) :=
  .both (.input circuit.output) (.all fun i : Fin circuit.gateCount =>
    .agree (.input (i.natAdd n)) ((circuit.gate i).renameInputs fun j => j.castLE (Nat.add_le_add_left i.isLt.le n)))

def batchProgram {q : Nat} (batch : Batch q) : Program q (traceWidth batch) where
  accepts i _ v := (validTraceFormula (batch i).2).eval v
  output replies := (List.ofFn replies).any id

def selectorFormula {q : Nat} (batch : Batch q) (i : Fin q) : UnboundedFormula (BitPosition (traceWidth batch)) :=
  let selector := UnboundedFormula.input (.inr ⟨i, none⟩)
  let answer := UnboundedFormula.input (.inl i)
  let pinZero := UnboundedFormula.all fun j : Fin (traceWidth batch i) => .neg (.input (.inr ⟨i, some j⟩))
  let correct := (validTraceFormula (batch i).2).renameInputs fun j => Sum.inr ⟨i, some j⟩
  .either (.both selector correct) (.both (.neg selector) (.both (.neg answer) pinZero))

def flatFormula {q : Nat} (batch : Batch q) : UnboundedFormula (BitPosition (traceWidth batch)) :=
  .both (.any fun i : Fin q => .input (.inl i)) (.all (selectorFormula batch))

def flatWidth {q : Nat} (batch : Batch q) : Nat := q + ∑ i, (traceWidth batch i + 1)

def flatIndices {q : Nat} (batch : Batch q) : BitPosition (traceWidth batch) ≃ Fin (flatWidth batch) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.sigmaCongrRight fun i => (finSuccEquiv (traceWidth batch i)).symm).trans
    finSigmaFinEquiv)).trans finSumFinEquiv

def flatCircuit {q : Nat} (batch : Batch q) : BooleanCircuit (flatWidth batch) :=
  BooleanCircuit.ofFormula ((flatFormula batch).renameInputs (flatIndices batch))

def compressedQuery {q : Nat} (batch : Batch q) : List Bool :=
  BinaryResidue.encodeParityCircuit ⟨flatWidth batch, flatCircuit batch⟩

def decodeBatch {q : Nat} (raw : Fin q → List Bool) : Batch q :=
  fun i => (BinaryResidue.readParityCircuit (raw i)).getD ⟨0, BooleanCircuit.constant 0 false⟩

def compressWords {q : Nat} (raw : Fin q → List Bool) : List Bool := compressedQuery (decodeBatch raw)

end NPOracle.ParityBatchOneQuery
