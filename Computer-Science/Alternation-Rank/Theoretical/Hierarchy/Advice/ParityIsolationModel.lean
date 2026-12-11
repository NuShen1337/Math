import Theoretical.Witness.ProbabilityModel
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi

namespace NPOracle.ParityIsolation

abbrev Vector (n : Nat) := Fin n → ZMod 2
abbrev Row (n : Nat) := Vector n × ZMod 2
abbrev Tape (n k : Nat) := Fin k → Row n

/-- One affine row of a random binary matrix, with an independent offset. -/
def rowValue {n : Nat} (row : Row n) (point : Vector n) : ZMod 2 :=
  (∑ i, row.1 i * point i) + row.2

def hashValue {n k : Nat} (tape : Tape n k) (point : Vector n) : Vector k :=
  fun j => rowValue (tape j) point

def survivors {n k : Nat} (witnesses : Finset (Vector n)) (tape : Tape n k) :=
  witnesses.filter fun point => hashValue tape point = 0

end NPOracle.ParityIsolation
