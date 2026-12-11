import Theoretical.Tiling.TilingBinaryClockModel

namespace NPOracle.GridTiling.TapeMachine.BinaryClock

def tapeSymbol (bits : List Bool) (index : Nat) : Symbol :=
  match index with
  | 0 => .marker
  | i + 1 => (bits[i]?).elim .blank .digit

def clockConfig {n : Nat} (bits : List Bool) (state : Control) (head : Fin (n + 1)) : Config Control Symbol n :=
  ⟨fun i => tapeSymbol bits i.val, state, head⟩

abbrev AcceptsAction := fun q s a => allowed q s a = true

end NPOracle.GridTiling.TapeMachine.BinaryClock
