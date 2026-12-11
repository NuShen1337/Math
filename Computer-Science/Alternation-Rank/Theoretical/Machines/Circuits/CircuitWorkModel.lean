import Theoretical.Machines.Circuits.BooleanCircuitModel

namespace NPOracle.BoolFormula

variable {α : Type}

private def combineWork (f : Bool → Bool → Bool) (a b : Bool × Nat) : Bool × Nat :=
  (f a.1 b.1, 1 + a.2 + b.2)

/-- Evaluate eagerly and count each visited formula node, including an input
read or a constant. This counter does not charge for transporting an index. -/
def evalWithWork (x : α → Bool) : BoolFormula α → Bool × Nat
  | .literal b => (b, 1)
  | .input i => (x i, 1)
  | .neg p => let r := evalWithWork x p; (!r.1, 1 + r.2)
  | .conj p q => combineWork (· && ·) (evalWithWork x p) (evalWithWork x q)
  | .disj p q => combineWork (· || ·) (evalWithWork x p) (evalWithWork x q)
  | .xor p q => combineWork Bool.xor (evalWithWork x p) (evalWithWork x q)

end NPOracle.BoolFormula

namespace NPOracle.BooleanCircuit

variable {n : Nat}

def valuesWithWork (C : BooleanCircuit n) (x : Transcript n) :
    (k : Nat) → k ≤ C.gateCount → Transcript (n + k) × Nat
  | 0, _ => (x, 0)
  | k + 1, h =>
    let prev := valuesWithWork C x k (Nat.le_of_succ_le h)
    let next := (C.gate ⟨k, h⟩).lower.evalWithWork prev.1
    (Fin.snoc prev.1 next.1, prev.2 + next.2)

def evalWithWork (C : BooleanCircuit n) (x : Transcript n) : Bool × Nat :=
  let result := C.valuesWithWork x C.gateCount (Nat.le_refl _)
  (result.1 C.output, result.2)

end NPOracle.BooleanCircuit
