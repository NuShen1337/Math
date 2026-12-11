import Theoretical.Machines.Core.StackMicrostepSquareModel
import Theoretical.Tiling.TilingBinaryClockInputModel

namespace NPOracle.StackMicrostep

open GridTiling GridTiling.TapeMachine GridTiling.TapeWindow

variable {K Λ σ Choice : Type} {Γ : K → Type}
variable [DecidableEq K] [Fintype Λ] [Fintype Choice] {program : Program Γ Λ σ Choice}

abbrev CounterTile := Window (Cell BinaryClock.Control BinaryClock.Symbol)
abbrev CounterStackTile (program : Program Γ Λ σ Choice) := CounterTile × StackTile program

def counterRules : Boundary.Rules CounterTile :=
  boundaryRules BinaryClock.allowed (fun _ => true) (fun _ => true)

noncomputable def counterStackRules (top bottom : CounterTile → StackTile program → Bool) :
    Boundary.Rules (CounterStackTile program) :=
  Boundary.twoTrackRules counterRules (squareRules (fun _ => true) (fun _ => true)) top bottom

noncomputable def counterStackInput [Fintype K] [Fintype σ] [∀ k, Fintype (Γ k)]
    (n : Nat) (top bottom : CounterTile → StackTile program → Bool)
    (code : Boundary.Tile (CounterStackTile program) ≃ Fin (Fintype.card (Boundary.Tile (CounterStackTile program)))) :
    TilingInput :=
  Boundary.input (counterStackRules top bottom) (n + 3) code

end NPOracle.StackMicrostep
