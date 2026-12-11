import Theoretical.Hierarchy.Advice.ParityIsolationCoinsModel
import Theoretical.Hierarchy.Advice.AdaptiveParityBitsModel

namespace NPOracle.TodaExistential

open ParityIsolation AdaptiveParityFlatten

noncomputable def parityBit {outer leaf : Nat} (verify : Transcript outer → Transcript leaf → Bool) (candidate : Transcript outer) : Bool :=
  eventCount (Transcript leaf) (fun w => verify candidate w = true) % 2 == 1

def tensorCheck {outer leaf k : Nat} (verify : Transcript outer → Transcript leaf → Bool) (tape : Tape outer k)
    (candidate : Transcript outer) (witness : Transcript leaf) : Bool :=
  if hashValue tape (assignmentVector candidate) = 0 then verify candidate witness else false

def splitWitness {outer leaf : Nat} (bits : Transcript (outer + leaf)) : Transcript outer × Transcript leaf :=
  (fun i => bits (i.castAdd leaf), fun i => bits (i.natAdd outer))

abbrev Slots (outer : Nat) := 9 * (outer + 3)

def width {outer : Nat} (leaf : Nat) : Fin (Slots outer) → Nat := fun _ => outer + leaf

def existentialProgram {outer leaf : Nat} (verify : Transcript outer → Transcript leaf → Bool) (tape : BatchTape outer) :
    Program (Slots outer) (width leaf) where
  accepts i _ bits :=
    let (j, k) := (finProdFinEquiv (m := 9) (n := outer + 3)).symm i
    let (candidate, witness) := splitWitness (outer := outer) (leaf := leaf) bits
    tensorCheck verify (tape j k) candidate witness
  output replies := (List.ofFn replies).any id

noncomputable def existentialParity {outer leaf : Nat} (verify : Transcript outer → Transcript leaf → Bool)
    (tape : BatchTape outer) : Bool :=
  eventCount (BitPosition (width (outer := outer) leaf) → Bool) (fun bits => checkBits (existentialProgram verify tape) bits = true) % 2 == 1

end NPOracle.TodaExistential
