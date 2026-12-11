import Theoretical.Machines.Core.StackMicrostepCounterModel

namespace NPOracle.StackMicrostep

open GridTiling GridTiling.TapeMachine GridTiling.TapeWindow

variable {K Λ σ Choice : Type} {Γ : K → Type}
variable [DecidableEq K] [Fintype Λ] [Fintype Choice] {program : Program Γ Λ σ Choice}

def payloadStart (input : K) (letter : Bool → Γ input) (main : Λ) (register : σ)
    (word : List Bool) : State Γ Λ σ :=
  ⟨⟨.ready (some main), register⟩, Function.update (fun _ => []) input (word.map letter)⟩

def counterReady (tile : CounterTile) : Bool :=
  decide (project tile.center = (.blank, if tile.left.isNone then some .start else none))

def payloadFromRight (tile : CounterTile) : Option Bool :=
  tile.right.bind fun c => match c.1 with
    | .digit b => some b
    | _ => none

noncomputable def counterTop (accept : σ → Bool) (counter : CounterTile) (stack : StackTile program) : Bool := by
  classical
  exact counterReady counter && decide (stack.center.1.current.val.phase = .ready none) &&
    accept stack.center.1.current.val.register

noncomputable def counterBottom (input : K) (letter : Bool → Γ input) (main : Λ) (register : σ)
    (counter : CounterTile) (stack : StackTile program) : Bool := by
  classical
  exact decide (stack.center.1.current.val = (⟨.ready (some main), register⟩ : Control Γ Λ σ) ∧
    stack.center.2 = Function.update (fun _ => none) input ((payloadFromRight counter).map letter))

noncomputable def payloadInput [Fintype K] [Fintype σ] [∀ k, Fintype (Γ k)]
    (n : Nat) (input : K) (letter : Bool → Γ input) (main : Λ) (register : σ) (accept : σ → Bool)
    (code : Boundary.Tile (CounterStackTile program) ≃ Fin (Fintype.card (Boundary.Tile (CounterStackTile program)))) :
    TilingInput :=
  counterStackInput n (counterTop accept) (counterBottom input letter main register) code

end NPOracle.StackMicrostep
