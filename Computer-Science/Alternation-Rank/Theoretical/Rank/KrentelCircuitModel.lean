import Theoretical.Rank.KrentelLayersModel
import Theoretical.Machines.Circuits.BooleanCircuitModel

namespace NPOracle.KrentelCircuit
open KrentelLayers

variable {k n : Nat}

abbrev Formula (k n : Nat) := UnboundedFormula (Fin (width k n))

def expected (i : Fin k) (t : Fin (width k n)) : Formula k n :=
  let a := finProdFinEquiv.symm t
  let b := finProdFinEquiv.symm a.2
  let v : Formula k n := if b.1 = 0 then .literal true else .input (wire i b.1 0)
  if a.1 = i then (if b.2 = 0 then v else .neg v) else .literal (decide (a.1 < i))

def matchesRow (i : Fin k) : Formula k n :=
  .all fun t => .agree (.input t) (expected i t)

def combine (V : Fin k → Formula k n) : Formula k n :=
  .any fun i => .both (matchesRow i) (V i)

def compile (V : Fin k → Formula k n) := BooleanCircuit.ofFormula (combine V)

end NPOracle.KrentelCircuit
