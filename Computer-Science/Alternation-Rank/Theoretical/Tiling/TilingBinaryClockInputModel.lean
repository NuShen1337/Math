import Theoretical.Tiling.TilingBinaryClockRunModel
import Theoretical.Tiling.TilingMachineTracksModel

namespace NPOracle.GridTiling.TapeMachine.BinaryClock

/-- A high one preserves all input positions, including any zeroes at
the high end of the payload. Tape digits are little endian. -/
def payloadNumber (bits : List Bool) : Nat := value (bits ++ [true])

def payloadTime (bits : List Bool) : Nat := elapsed (payloadNumber bits)

/-- The original raw tiling format carries the fixed rules and the size
computed from the payload. -/
def payloadTilingWord {R A : Type} [DecidableEq R] [DecidableEq A] [Fintype R] [Fintype A]
    (bits : List Bool) (second : R → A → Instruction R A → Bool) (start : R)
    (transfer : Symbol → A) (accepts : R → Bool)
    (code : TrackTile Control Symbol R A ≃ Fin (Fintype.card (TrackTile Control Symbol R A))) : List Bool :=
  encodeTilingInput (trackInput allowed second (blankStartAcceptEnd .blank .start accepts)
    (copyAtBottom transfer start) code (payloadTime bits))

end NPOracle.GridTiling.TapeMachine.BinaryClock
