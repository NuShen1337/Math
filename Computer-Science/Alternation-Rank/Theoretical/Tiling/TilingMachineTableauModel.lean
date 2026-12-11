import Theoretical.Tiling.TilingMachineStepModel

namespace NPOracle.GridTiling.TapeMachine

open TapeWindow (Window)

variable {Q S : Type} {n time : Nat}

abbrev Run (allowed : Transition Q S) (configs : Fin (time + 1) → Config Q S n) : Prop :=
  ∀ t u : Fin (time + 1), t.val + 1 = u.val → step allowed (configs t) (configs u)

abbrev Tiles (Q S : Type) (time n : Nat) :=
  Fin (time + 1) → Fin (n + 1) → Window (Cell Q S)

def centerRow (tiles : Tiles Q S time n) (t : Fin (time + 1)) (i : Fin (n + 1)) : Cell Q S :=
  (tiles t i).center

structure MachineTableau (allowed : Transition Q S) (tiles : Tiles Q S time n) : Prop where
  windows : TapeWindow.Tableau (rowRule allowed) tiles
  heads : ∀ t, singleHead (centerRow tiles t)

/-- A local tableau with prescribed initial and final configurations.
Only the selected instruction is erased from its boundary rows. -/
def TableauBetween (allowed : Transition Q S) (first last : Config Q S n)
    (tiles : Tiles Q S time n) : Prop :=
  MachineTableau allowed tiles ∧
    project ∘ centerRow tiles 0 = first.projected ∧
    project ∘ centerRow tiles (Fin.last time) = last.projected

end NPOracle.GridTiling.TapeMachine
