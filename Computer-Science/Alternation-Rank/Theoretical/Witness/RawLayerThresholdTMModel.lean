import Theoretical.Witness.LayerThresholdInputTMModel
import Theoretical.Machines.Core.StackPhaseLink

namespace NPOracle.OracleDiagonal.RawLayerThresholdTM

open Turing

abbrev Slot := LayerThresholdInputTM.Slot ⊕ Unit
abbrev Alphabet := fun _ : Slot => Bool
abbrev Register := LayerThresholdInputTM.Register ⊕ Option Bool

inductive Label where
  | input (l : LayerThresholdInputTM.Label)
  | mark (l : ClockedLayerMarkTM.Phase)
  | afterInput | finish
  deriving DecidableEq

instance : Fintype Label := Fintype.ofEquiv (LayerThresholdInputTM.Label ⊕ (ClockedLayerMarkTM.Phase ⊕ Bool))
  ⟨fun | .inl l => .input l | .inr (.inl l) => .mark l | .inr (.inr false) => .afterInput | .inr (.inr true) => .finish,
    fun | .input l => .inl l | .mark l => .inr (.inl l) | .afterInput => .inr (.inr false) | .finish => .inr (.inr true),
    by rintro (l | (l | b)); all_goals first | rfl | cases b <;> rfl,
    by intro l; cases l <;> rfl⟩

abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Cfg := TM2.Cfg Alphabet Label Register

def inputPhase : StackPhaseLink.Phase LayerThresholdInputTM.Alphabet LayerThresholdInputTM.Label
    LayerThresholdInputTM.Register Alphabet Label Register where
  slot := .inl
  alphabet _ := rfl
  load := Sum.elim id (fun _ => {})
  save := .inl
  label := .input
  stop := .afterInput

def markSlot : ClockedLayerMarkTM.Slot → Slot
  | .remaining => .inl .marks
  | .reverseAddress => .inl .reversedAddress
  | .query => .inr ()

def markPhase : StackPhaseLink.Phase ClockedLayerMarkTM.Alphabet ClockedLayerMarkTM.Phase (Option Bool)
    Alphabet Label Register where
  slot := markSlot
  alphabet _ := rfl
  load := Sum.elim (fun _ => none) id
  save := .inr
  label := .mark
  stop := .finish

def earlyResult (r : Register) : Option Bool :=
  r.elim LayerThresholdInputTM.Register.result id

def instructions (choice : Bool) : Label → Code
  | .input l => StackPhaseLink.code inputPhase (LayerThresholdInputTM.instructions l)
  | .afterInput => .branch (fun r => (earlyResult r).isSome)
      (.load (fun r => .inr (earlyResult r)) .halt)
      (.load (fun _ => .inr none) (.goto fun _ => .mark .guess))
  | .mark l => StackPhaseLink.code markPhase (ClockedLayerMarkTM.instructions choice l)
  | .finish => .halt

abbrev machine : FinTM2 where
  K := Slot
  k₀ := .inl .raw
  k₁ := .inr ()
  Γ := Alphabet
  Λ := Label
  main := .input .tag
  σ := Register
  initialState := .inl {}
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions false

def step (O : Oracle) (choice : Bool) (c : Cfg) : Option Cfg :=
  match c.l with
  | some (.mark .ask) => some ⟨some .finish, .inr (some (O (c.stk (.inr ())))), c.stk⟩
  | _ => TM2.step (instructions choice) c

def accepts (c : Cfg) : Prop := c.l = none ∧ c.var = .inr (some true)

end NPOracle.OracleDiagonal.RawLayerThresholdTM
