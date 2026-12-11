import Theoretical.Hierarchy.Advice.RawParityFiniteMachine
import Theoretical.Machines.Core.TM2ClockCircuitModel
import Theoretical.Hierarchy.Advice.BoundedFanInCompilerModel

namespace NPOracle.RawParityWitnessVerifierTM

open BoundedTM2 LocalArithmetization LocalArithmetization.BoundedFanInCompiler

def capacity (length : Nat) : Nat := length + timeBound length * machinePushBound machine + 1

def inputCell {n cap : Nat} (wire : Fin n → Fin (n + n)) (i : Fin cap) (value : Option Bool) :
    UnboundedFormula (Fin (n + n)) :=
  if h : i.val < n then
    match value with
    | none => .literal false
    | some false => .neg (.input (wire ⟨i.val, h⟩))
    | some true => .input (wire ⟨i.val, h⟩)
  else .literal (decide (value = none))

/-- Only the input literals vary with the original word and witness.
The initial state, output position, machine and clock depend on length. -/
def initialForm (n : Nat) : ConfigurationFormula Alphabet Label Register (capacity n) (Fin (n + n)) where
  label := fun l => .literal (decide (some (.prepare .arity) = l))
  register := fun r => .literal (decide (({} : Register) = r))
  cells := fun k i value => match k with
    | .prepare .word => inputCell (fun j => j.castAdd n) i value
    | .prepare .witness => inputCell (fun j => j.natAdd n) i value
    | k => .literal (decide ((none : Option (Alphabet k)) = value))

def outputBit (n : Nat) : ConfigurationBit Alphabet Label Register (capacity n) :=
  .inr (.inr ⟨.evaluate .results, ⟨0, by unfold capacity; omega⟩, some true⟩)

def parityCircuit (n : Nat) : BooleanCircuit (n + n) :=
  clockCircuit instructions (timeBound n) (initialForm n) (outputBit n)

def parityGateCircuit (n : Nat) : GateCircuit (n + n) := lowerCircuit (parityCircuit n)

def parityCircuitNodeBound (n : Nat) : Nat :=
  (timeBound n + 1) * (enumerateBits Alphabet Label Register (capacity n)).length * max 2 (stepSizeBound instructions 1)

end NPOracle.RawParityWitnessVerifierTM
