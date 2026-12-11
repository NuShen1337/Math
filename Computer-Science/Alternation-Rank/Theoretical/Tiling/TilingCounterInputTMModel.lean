import Theoretical.Tiling.TilingCounterSideTMModel
import Theoretical.Machines.Core.StackPhaseLink

namespace NPOracle.GridTiling.TapeMachine.BinaryClock.CounterInputTM

open Turing ThresholdEncoding

def header (I : TilingInput) : List Bool :=
  unary I.tiles ++ unary I.corner.val ++ encodeTable I.horizontal ++ encodeTable I.vertical

def inputWord (I : TilingInput) (bits : List Bool) : List Bool :=
  header I ++ (counterSideWord bits).getD []

def fixedInput {R A : Type} [DecidableEq R] [DecidableEq A] [Fintype R] [Fintype A]
    (second : R → A → Instruction R A → Bool) (start : R)
    (transfer : Symbol → A) (accepts : R → Bool)
    (code : TrackTile Control Symbol R A ≃ Fin (Fintype.card (TrackTile Control Symbol R A))) : TilingInput :=
  trackInput allowed second (blankStartAcceptEnd .blank .start accepts) (copyAtBottom transfer start) code 0

inductive Label
  | side (l : SideTM.Label)
  | header
  deriving DecidableEq

instance : Fintype Label :=
  Fintype.ofEquiv (SideTM.Label ⊕ Unit)
    ⟨fun | .inl l => .side l | .inr _ => .header, fun | .side l => .inl l | .header => .inr (),
      by rintro (l | ⟨⟩) <;> rfl, by intro l; cases l <;> rfl⟩

abbrev Code := TM2.Stmt SideTM.Alphabet Label (Option Bool)
abbrev Cfg := TM2.Cfg SideTM.Alphabet Label (Option Bool)

def sidePhase :
    StackPhaseLink.Phase SideTM.Alphabet SideTM.Label (Option Bool) SideTM.Alphabet Label (Option Bool) where
  slot := id
  alphabet _ := rfl
  load := id
  save := id
  label := .side
  stop := .header

def prepend : List Bool → Code → Code
  | [], tail => tail
  | b :: bits, tail => prepend bits (.push .output (fun _ => b) tail)

def instructions (constant : List Bool) : Label → Code
  | .side l => StackPhaseLink.code sidePhase (SideTM.instructions l)
  | .header => prepend constant .halt

abbrev machine (constant : List Bool) : FinTM2 where
  K := SideTM.Stack
  Γ := SideTM.Alphabet
  Λ := Label
  σ := Option Bool
  k₀ := .source
  k₁ := .output
  main := .side .seed
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions constant

end NPOracle.GridTiling.TapeMachine.BinaryClock.CounterInputTM
