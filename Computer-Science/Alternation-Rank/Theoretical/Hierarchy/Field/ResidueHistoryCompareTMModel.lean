import Theoretical.Hierarchy.Field.ResidueQueryTemplateModel
import Theoretical.Machines.Circuits.CircuitEvalTMModel

namespace NPOracle.BinaryResidue

def historyBits {h : Nat} (history : List (Coefficients h)) : Fin (history.length * h) → Bool := fun k =>
  let slot : Fin history.length × Fin h := finProdFinEquiv.symm k
  coefficientBit (history[slot.1.val] slot.2)

def compareHistoryFormula {h : Nat} (length wire : Nat) (expected : Coefficients h) :
    UnboundedFormula (Fin (length * h)) :=
  if hw : wire < length then .all (fun i : Fin h =>
    let atom := UnboundedFormula.input (finProdFinEquiv (⟨wire, hw⟩, i))
    if coefficientBit (expected i) then atom else atom.neg)
  else .literal (equalCodes (fun _ => 0) expected)

def compareHistoryCircuit {h : Nat} (length wire : Nat) (expected : Coefficients h) : BooleanCircuit (length * h) :=
  BooleanCircuit.ofFormula (compareHistoryFormula length wire expected)

def compareHistoryJob {h : Nat} (history : List (Coefficients h)) : QuerySlot h → Option CircuitEvalTM.Invocation
  | .fixed _ => none
  | .compare wire expected => some ⟨_, compareHistoryCircuit history.length wire expected, historyBits history⟩

def historyComparisonJobs {h : Nat} (history : List (Coefficients h)) (slots : List (QuerySlot h)) :
    List CircuitEvalTM.Invocation := (slots.filterMap (compareHistoryJob history)).reverse

def historyCompareClock (h length : Nat) : Nat :=
  let inputs := length * h
  2 * inputs + ((2 * (inputs + 1) + 3) * (3 * (1 + 2 * h)) + 1 + (2 * (inputs + 1) + 4) - 1) + (inputs + 1)

end NPOracle.BinaryResidue
