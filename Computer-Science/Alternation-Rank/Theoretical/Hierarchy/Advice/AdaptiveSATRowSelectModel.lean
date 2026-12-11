import Theoretical.Hierarchy.Advice.AdaptiveSATBlocksModel
import Theoretical.Machines.Core.FirstSetBitTMModel
import Theoretical.Machines.Core.FixedBlockSelectTMModel
import Theoretical.Machines.Core.StackPhaseLink

namespace NPOracle.AdaptiveSATRowSelect

open Turing

abbrev Stack := Unit ⊕ FixedBlockSelectTM.Stack
abbrev Label := FirstSetBitTM.Label ⊕ (FixedBlockSelectTM.Label ⊕ Bool)
abbrev Register := Option Bool ⊕ FixedBlockSelectTM.Register

abbrev Alphabet : Stack → Type
  | .inl _ => Bool
  | .inr k => FixedBlockSelectTM.Alphabet k

abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Tapes := ∀ k : Stack, List (Alphabet k)

def maskSlot : FirstSetBitTM.Stack → Stack
  | false => .inl ()
  | true => .inr .index

def maskPhase : StackPhaseLink.Phase FirstSetBitTM.Alphabet FirstSetBitTM.Label (Option Bool)
    Alphabet Label Register where
  slot := maskSlot
  alphabet k := by cases k <;> rfl
  label := .inl
  stop := .inr (.inr false)
  load := Sum.elim id (fun _ => none)
  save := .inl

def selectPhase : StackPhaseLink.Phase FixedBlockSelectTM.Alphabet FixedBlockSelectTM.Label
    FixedBlockSelectTM.Register Alphabet Label Register where
  slot := .inr
  alphabet _ := rfl
  label := fun l => .inr (.inl l)
  stop := .inr (.inr true)
  load := Sum.elim (fun _ => {}) id
  save := .inr

def instructions : Label → Code
  | .inl l => StackPhaseLink.code maskPhase (FirstSetBitTM.instructions l)
  | .inr (.inl l) => StackPhaseLink.code selectPhase (FixedBlockSelectTM.instructions l)
  | .inr (.inr false) => .load (fun _ => .inr {}) (.goto fun _ => .inr (.inl .choose))
  | .inr (.inr true) => .halt

def machine : FinTM2 where
  K := Stack
  Γ := Alphabet
  Λ := Label
  σ := Register
  k₀ := .inr .source
  k₁ := .inr .output
  main := .inl .scan
  initialState := .inl none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

def source (table : List Bool) (width : Nat) : Tapes
  | .inl _ => []
  | .inr k => (FixedBlockSelectTM.start table width 0).stk k

noncomputable def start (mask table : List Bool) (width : Nat) : Cfg :=
  StackPhaseLink.image maskPhase (source table width) (FirstSetBitTM.start mask)

def timeBound (rows width : Nat) : Nat := FirstSetBitTM.timeBound rows + rows * (2 * width + 3) + 2

end NPOracle.AdaptiveSATRowSelect
