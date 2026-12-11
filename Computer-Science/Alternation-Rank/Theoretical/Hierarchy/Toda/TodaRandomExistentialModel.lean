import Theoretical.Hierarchy.Toda.TodaExistentialModel

namespace NPOracle.TodaExistential

open ParityIsolation

abbrev DoubleTape (n : Nat) := BatchTape n × BatchTape n

noncomputable def repeatedExistential {outer leaf : Nat} (verify : Transcript outer → Transcript leaf → Bool)
    (tape : DoubleTape outer) : Bool := existentialParity verify tape.1 || existentialParity verify tape.2

noncomputable def sharedExistential {Seed : Type} {outer leaf : Nat}
    (verify : Seed → Transcript outer → Transcript leaf → Bool) (tape : Seed × DoubleTape outer) : Bool :=
  repeatedExistential (verify tape.1) tape.2

def wrongSomewhere {Seed : Type} {outer leaf : Nat} (verify : Seed → Transcript outer → Transcript leaf → Bool)
    (truth : Transcript outer → Bool) (seed : Seed) : Prop :=
  ∃ x, parityBit (verify seed) x ≠ truth x

end NPOracle.TodaExistential
