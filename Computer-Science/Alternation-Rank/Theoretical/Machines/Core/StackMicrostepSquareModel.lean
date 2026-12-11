import Theoretical.Machines.Core.StackMicrostepTableauModel
import Theoretical.Tiling.TilingTwoTracksModel

namespace NPOracle.StackMicrostep

open GridTiling GridTiling.TapeWindow GridTiling.TapeMachine

variable {K Λ σ Choice : Type} {Γ : K → Type} {n : Nat}
variable [DecidableEq K] [Fintype Λ] [Fintype Choice] {program : Program Γ Λ σ Choice}

abbrev StackTile (program : Program Γ Λ σ Choice) := Window (RowCell program)

noncomputable def squareRules (top bottom : StackTile program → Bool) : Boundary.Rules (StackTile program) := by
  classical
  exact {
    horizontal := fun a b => decide (horizontal a b)
    vertical := fun a b => decide (vertical a b.center)
    firstColumn := fun w => decide (firstColumn w)
    lastColumn := fun w => decide (lastColumn w)
    firstRow := top
    lastRow := bottom }

def viewSquare (tiles : Boundary.Track (StackTile program) (n + 3)) : Tableau program n n :=
  fun t i => tiles (squareCell n t) (squareCell n i)

def squareFromView (view : Tableau program n n) : Boundary.Track (StackTile program) (n + 3) :=
  fun t i => view ((squareCell n).symm t) ((squareCell n).symm i)

end NPOracle.StackMicrostep
