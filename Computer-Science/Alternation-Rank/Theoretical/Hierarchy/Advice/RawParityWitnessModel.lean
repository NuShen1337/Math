import Theoretical.Hierarchy.Advice.RawParityCircuitCheckerModel

namespace NPOracle.BinaryResidue

open LocalArithmetization LocalArithmetization.CoordinateCircuit

def circuitWitnessAtWidth {n width : Nat} (arity : n ≤ width) (C : BooleanCircuit n)
    (witness : Fin width → Bool) : Bool :=
  (C.eval (fun i => witness (i.castLE arity))) &&
    decide (∀ i : Fin width, n ≤ i.val → witness i = false)

/-- Every input word of a given length uses that many witness positions.
Unused witness positions must all be zero, including for zero arity. -/
def rawParityWitness (word : List Bool) (witness : Fin word.length → Bool) : Bool :=
  match readParityCircuit word with
  | none => false
  | some q => if h : q.1 ≤ word.length then circuitWitnessAtWidth h q.2 witness else false

noncomputable def rawParityWitnessCount (word : List Bool) : Nat :=
  eventCount (Fin word.length → Bool) (fun witness => rawParityWitness word witness = true)

end NPOracle.BinaryResidue
