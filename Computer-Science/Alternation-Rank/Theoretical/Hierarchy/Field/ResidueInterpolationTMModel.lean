import Theoretical.Hierarchy.Field.ResidueLookupTMModel

namespace NPOracle.UnboundedFormula

def renameInputs {A B : Type} (wire : A → B) : UnboundedFormula A → UnboundedFormula B
  | .literal b => .literal b
  | .input i => .input (wire i)
  | .neg p => .neg (renameInputs wire p)
  | .all args => .all (fun i => renameInputs wire (args i))
  | .any args => .any (fun i => renameInputs wire (args i))

end NPOracle.UnboundedFormula

namespace NPOracle.BinaryResidue

def lagrangeTerm {h D : Nat} (modulus : Coefficients h) (nodes : Fin (D + 1) → Coefficients h)
    (i : Fin (D + 1)) (point sample : Coefficients h) : Coefficients h :=
  multiply modulus sample (productCodes modulus (List.ofFn fun j =>
    if j = i then oneCoeffs h else multiply modulus (inverse modulus (subtract (nodes i) (nodes j)))
      (subtract point (nodes j))))

def interpolationInput {h D : Nat} (point : Coefficients h) (samples : Fin (D + 1) → Coefficients h) :
    Fin ((D + 2) * h) → Bool := fun k =>
  let slot : Fin (D + 2) × Fin h := finProdFinEquiv.symm k
  Fin.cases (vectorCode h point) (fun j => vectorCode h (samples j)) slot.1 slot.2

def lagrangeRule {h D : Nat} (modulus : Coefficients h) (nodes : Fin (D + 1) → Coefficients h)
    (coordinate : Fin h) (j : Fin (D + 1)) (input : Fin (h + h) → Bool) : Bool :=
  coefficientBit (lagrangeTerm modulus nodes j
    ((vectorCode h).symm (fun k => input (k.castAdd h)))
    ((vectorCode h).symm (fun k => input (k.natAdd h))) coordinate)

def termInputWire {h D : Nat} (j : Fin (D + 1)) : Fin (h + h) → Fin ((D + 2) * h) :=
  Fin.addCases (fun k => finProdFinEquiv ((0 : Fin (D + 2)), k)) (fun k => finProdFinEquiv (j.succ, k))

def termGateFormula {h D : Nat} (modulus : Coefficients h) (nodes : Fin (D + 1) → Coefficients h)
    (coordinate : Fin h) (j : Fin (D + 1)) (position : Nat) : UnboundedFormula (Fin ((D + 2) * h + position)) :=
  (lookupFormula (lagrangeRule modulus nodes coordinate j)).renameInputs (fun k => (termInputWire j k).castAdd position)

def parityGateFormula {n terms position : Nat} (hlater : terms ≤ position) (hbound : position < terms + terms) :
    UnboundedFormula (Fin (n + position)) :=
  let j := position - terms
  let current := UnboundedFormula.input ⟨n + j, by omega⟩
  if hj : 0 < j then
    UnboundedFormula.xor (.input ⟨n + (position - 1), by omega⟩) current
  else current

/-- Each Lagrange term is one bounded table gate. Subsequent gates accumulate
the selected coefficient by XOR, reusing previous wires. -/
def interpolationBitCircuit {h D : Nat} (modulus : Coefficients h)
    (nodes : Fin (D + 1) → Coefficients h) (coordinate : Fin h) : BooleanCircuit ((D + 2) * h) where
  gateCount := (D + 1) + (D + 1)
  gate i := if hi : i.val < D + 1 then termGateFormula modulus nodes coordinate ⟨i.val, hi⟩ i.val
    else parityGateFormula (terms := D + 1) (Nat.not_lt.mp hi) i.isLt
  output := ⟨(D + 2) * h + ((D + 1) + (D + 1) - 1), by omega⟩

def interpolationNodeBound (h D : Nat) : Nat := ((D + 1) + (D + 1)) * (lookupNodeBound (h + h) + 9)

def interpolationClock (h D : Nat) : Nat :=
  let inputs := (D + 2) * h
  let gates := (D + 1) + (D + 1)
  let wires := inputs + gates
  2 * inputs + ((2 * wires + 3) * (3 * interpolationNodeBound h D) + gates + (2 * wires + 4) - 1) + wires

end NPOracle.BinaryResidue
