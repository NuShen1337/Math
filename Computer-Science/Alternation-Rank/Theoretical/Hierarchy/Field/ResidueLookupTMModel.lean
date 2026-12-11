import Theoretical.Hierarchy.Field.BinaryResidueCircuitModel
import Theoretical.Machines.Circuits.CircuitEvalTMModel

namespace NPOracle.BinaryResidue

open BinaryIrreducible LocalArithmetization.CoordinateCircuit

def exactPattern {n : Nat} (expected : Fin n → Bool) : UnboundedFormula (Fin n) :=
  .all (fun i => if expected i then .input i else .neg (.input i))

def lookupFormula {n : Nat} (rule : (Fin n → Bool) → Bool) : UnboundedFormula (Fin n) :=
  anyList ((coefficientVectors n).map fun v =>
    if rule (vectorCode n v) then exactPattern (vectorCode n v) else .literal false)

def lookupCircuit {n : Nat} (rule : (Fin n → Bool) → Bool) : BooleanCircuit n :=
  BooleanCircuit.ofFormula (lookupFormula rule)

def lookupNodeBound (n : Nat) : Nat := 1 + 2 ^ n * (1 + 2 * n)

def lookupClock (n : Nat) : Nat :=
  2 * n + ((2 * (n + 1) + 3) * (3 * lookupNodeBound n) + 1 + (2 * (n + 1) + 4) - 1) + (n + 1)

def multiplyBitCircuit {h : Nat} (modulus : Coefficients h) (i : Fin h) : BooleanCircuit (h + h) :=
  lookupCircuit (fun input => coefficientBit (multiply modulus
    ((vectorCode h).symm (fun j => input (j.castAdd h)))
    ((vectorCode h).symm (fun j => input (j.natAdd h))) i))

def inverseBitCircuit {h : Nat} (modulus : Coefficients h) (i : Fin h) : BooleanCircuit h :=
  lookupCircuit (fun input => coefficientBit (inverse modulus ((vectorCode h).symm input) i))

end NPOracle.BinaryResidue
