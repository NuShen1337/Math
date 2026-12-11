import Theoretical.Tiling.TilingBinaryClockStepModel

namespace NPOracle.GridTiling.TapeMachine.BinaryClock

variable {n : Nat}

inductive ClockRun : Config Control Symbol n → Nat → Config Control Symbol n → Prop where
  | refl (c : Config Control Symbol n) : ClockRun c 0 c
  | move {a b c : Config Control Symbol n} {k : Nat}
      (first : step AcceptsAction a b) (later : ClockRun b k c) : ClockRun a (k + 1) c

def clockHead (index : Nat) (fits : index ≤ n) : Fin (n + 1) := ⟨index, by omega⟩

end NPOracle.GridTiling.TapeMachine.BinaryClock
