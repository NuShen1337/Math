import Paper.EmptyIndependentModel
import Theoretical.Machines.Circuits.BooleanCircuitModel

namespace NPOracle.IndependentCircuit
open EmptyIndependent UnboundedFormula

variable {m n : Nat}

/-- One clause per ordered pair, including diagonal pairs. -/
def check (H : Graph m) (k : Nat) : UnboundedFormula (Fin (m+k)) :=
  .all fun t : Fin (m*m) =>
    let p := finProdFinEquiv.symm t
    .neg (.both (.literal (H p.1 p.2))
      (.both (.input (p.1.castAdd k)) (.input (p.2.castAdd k))))

/-- Gate zero initializes parity. The final gate combines parity and the edge check. -/
def gate (H : Graph m) (i : Fin (m+2)) : UnboundedFormula (Fin (m+i.val)) :=
  if last : i.val = m+1 then
    .both (check H i.val) (.input ⟨m+m,by omega⟩)
  else if z : i.val = 0 then .literal false
  else .xor (.input ⟨m+(i.val-1),by omega⟩) (.input ⟨i.val-1,by omega⟩)

def build (H : Graph m) : BooleanCircuit m where
  gateCount := m+2
  gate := gate H
  output := (Fin.last (m+1)).natAdd m

def compile (H : Graph n) := build (doubled H)

end NPOracle.IndependentCircuit
