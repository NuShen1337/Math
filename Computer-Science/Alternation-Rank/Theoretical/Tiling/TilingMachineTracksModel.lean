import Theoretical.Tiling.TilingMachineSquareModel
import Theoretical.Tiling.TilingTwoTracksModel

namespace NPOracle.GridTiling.TapeMachine

open TapeWindow (Window)

variable {Q₁ S₁ Q₂ S₂ : Type}

abbrev JointTest (Q₁ S₁ Q₂ S₂ : Type) := Bool → (S₁ × Option Q₁) → (S₂ × Option Q₂) → Bool

abbrev TrackCell (Q₁ S₁ Q₂ S₂ : Type) := Window (Cell Q₁ S₁) × Window (Cell Q₂ S₂)

abbrev TrackTile (Q₁ S₁ Q₂ S₂ : Type) := Boundary.Tile (TrackCell Q₁ S₁ Q₂ S₂)

def startConfig {Q S : Type} {n : Nat} (tape : Fin (n + 1) → S) (state : Q) : Config Q S n :=
  ⟨tape, state, 0⟩

def jointWindowTest (test : JointTest Q₁ S₁ Q₂ S₂) (a : Window (Cell Q₁ S₁)) (b : Window (Cell Q₂ S₂)) : Bool :=
  test a.left.isNone (project a.center) (project b.center)

def trackRules [DecidableEq Q₁] [DecidableEq S₁] [DecidableEq Q₂] [DecidableEq S₂]
    (first : Q₁ → S₁ → Instruction Q₁ S₁ → Bool) (second : Q₂ → S₂ → Instruction Q₂ S₂ → Bool)
    (top bottom : JointTest Q₁ S₁ Q₂ S₂) : Boundary.Rules (TrackCell Q₁ S₁ Q₂ S₂) :=
  Boundary.twoTrackRules (boundaryRules first (fun _ => true) (fun _ => true))
    (boundaryRules second (fun _ => true) (fun _ => true)) (jointWindowTest top) (jointWindowTest bottom)

def trackInput [DecidableEq Q₁] [DecidableEq S₁] [DecidableEq Q₂] [DecidableEq S₂]
    [Fintype Q₁] [Fintype S₁] [Fintype Q₂] [Fintype S₂]
    (first : Q₁ → S₁ → Instruction Q₁ S₁ → Bool) (second : Q₂ → S₂ → Instruction Q₂ S₂ → Bool)
    (top bottom : JointTest Q₁ S₁ Q₂ S₂)
    (code : TrackTile Q₁ S₁ Q₂ S₂ ≃ Fin (Fintype.card (TrackTile Q₁ S₁ Q₂ S₂))) (n : Nat) : TilingInput :=
  Boundary.input (trackRules first second top bottom) (n + 3) code

/-- Start with a blank first tape and the head on its leftmost cell. At
the top edge, the second machine must be in an accepting state. -/
def blankStartAcceptEnd [DecidableEq Q₁] [DecidableEq S₁]
    (blank : S₁) (start : Q₁) (accepts : Q₂ → Bool) :
    JointTest Q₁ S₁ Q₂ S₂ :=
  fun west a b =>
    decide (a.1 = blank ∧ a.2 = if west then some start else none) &&
    b.2.elim true accepts

/-- Pass the final symbols of the first machine to the second at the
bottom edge and install its initial state in the leftmost cell. -/
def copyAtBottom [DecidableEq Q₂] [DecidableEq S₂] (transfer : S₁ → S₂) (start : Q₂) :
    JointTest Q₁ S₁ Q₂ S₂ :=
  fun west a b => decide (b.1 = transfer a.1 ∧ b.2 = if west then some start else none)

end NPOracle.GridTiling.TapeMachine
