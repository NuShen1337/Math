import Theoretical.Machines.Circuits.UnboundedFormulaModel
import Mathlib.Data.Fin.Tuple.Basic

namespace NPOracle

/-- A topologically ordered circuit. Each gate may refer to the original
inputs and to all earlier gate values. Subcircuits can share those values. -/
structure BooleanCircuit (n : Nat) where
  gateCount : Nat
  gate : (i : Fin gateCount) → UnboundedFormula (Fin (n + i.val))
  output : Fin (n + gateCount)

namespace BooleanCircuit

variable {n : Nat}

def formulaNodes (C : BooleanCircuit n) : Nat :=
  ((List.finRange C.gateCount).map fun i => (C.gate i).size).sum

def values (C : BooleanCircuit n) (x : Transcript n) : (k : Nat) → k ≤ C.gateCount → Transcript (n + k)
  | 0, _ => x
  | k + 1, h =>
    let earlier := values C x k (Nat.le_of_succ_le h)
    let bit := (C.gate ⟨k, h⟩).eval earlier
    Fin.snoc earlier bit

def eval (C : BooleanCircuit n) (x : Transcript n) : Bool :=
  C.values x C.gateCount (Nat.le_refl _) C.output

def ofFormula (p : UnboundedFormula (Fin n)) : BooleanCircuit n where
  gateCount := 1
  gate i := (Fin.eq_zero i ▸ p : UnboundedFormula (Fin (n + i.val)))
  output := Fin.last n

def constant (n : Nat) (b : Bool) : BooleanCircuit n := ofFormula (.literal b)

def projection (i : Fin n) : BooleanCircuit n := ⟨0, fun j => j.elim0, i⟩

/-- Each gate formula reads the prefix just before that gate. -/
def Runs (C : BooleanCircuit n) (x : Transcript n) (v : Transcript (n + C.gateCount)) : Prop :=
  (∀ i : Fin n, v (i.castAdd C.gateCount) = x i) ∧
    ∀ i : Fin C.gateCount,
      v (i.natAdd n) = (C.gate i).eval (fun j => v ⟨j.val, by omega⟩)

end BooleanCircuit

end NPOracle
