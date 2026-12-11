import Theoretical.Quantum.OrderedGramSDPModel

namespace NPOracle.QuantumQuery

def widthFromList (widths : List Nat) (t : Nat) : Nat :=
  widths[t]?.getD 0

def positiveWidths (width : Nat → Nat) (r : Nat) : List Nat :=
  (List.ofFn fun t : Fin r => width t.val).filter (· != 0)

end NPOracle.QuantumQuery
