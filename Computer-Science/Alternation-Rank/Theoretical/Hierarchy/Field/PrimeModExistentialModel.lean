import Theoretical.Hierarchy.Field.PrimeModReadoutModel
import Theoretical.Hierarchy.Toda.TodaExistentialModel

namespace NPOracle.PrimeModReadout

open ParityIsolation TodaExistential

def tensorVerify {outer k : Nat} {W : Type} (verify : Transcript outer → W → Bool) (tape : Tape outer k)
    (w : Transcript outer × W) : Bool :=
  if hashValue tape (assignmentVector w.1) = 0 then verify w.1 w.2 else false

def isolateVerify {outer : Nat} {W : Type} (verify : Transcript outer → W → Bool) (tape : BatchTape outer)
    (i : Fin (Slots outer)) : Transcript outer × W → Bool :=
  let (copy, width) := (finProdFinEquiv (m := 9) (n := outer + 3)).symm i
  tensorVerify verify (tape copy width)

def modExistentialVerifier {p outer : Nat} {W : Type} (verify : Transcript outer → W → Bool) (tape : BatchTape outer) :
    (Transcript (Slots outer) × (Fin (Slots outer) → Block p (Transcript outer × W))) → Bool :=
  flatVerify (isolateVerify verify tape) (fun answers => (List.ofFn answers).any id)

end NPOracle.PrimeModReadout
