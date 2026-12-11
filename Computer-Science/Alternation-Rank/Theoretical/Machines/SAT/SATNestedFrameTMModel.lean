import Theoretical.Machines.BitOracle.BitPairFrameTMModel
import Theoretical.Machines.Core.StackPhaseLink

namespace NPOracle.SATNestedFrameTM

open Turing

abbrev Stack := BitPairFrameTM.Stack ⊕ Unit
abbrev Label := BitPairFrameTM.Label ⊕ (BitPairFrameTM.Label ⊕ Bool)
abbrev Register := Option Bool ⊕ Option Bool

abbrev Alphabet : Stack → Type
  | .inl k => BitPairFrameTM.Alphabet k
  | .inr _ => Bool

abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Tapes := ∀ k : Stack, List (Alphabet k)

def inner : StackPhaseLink.Phase BitPairFrameTM.Alphabet BitPairFrameTM.Label (Option Bool) Alphabet Label Register where
  slot := .inl
  alphabet _ := rfl
  load := Sum.elim id (fun _ => none)
  save := .inl
  label := .inl
  stop := .inr (.inr false)

def outerSlot : BitPairFrameTM.Stack → Stack
  | .left => .inl .output
  | .right => .inr ()
  | .output => .inl .left
  | k => .inl k

def outer : StackPhaseLink.Phase BitPairFrameTM.Alphabet BitPairFrameTM.Label (Option Bool) Alphabet Label Register where
  slot := outerSlot
  alphabet k := by cases k <;> rfl
  load := Sum.elim (fun _ => none) id
  save := .inr
  label := fun l => .inr (.inl l)
  stop := .inr (.inr true)

def instructions : Label → Code
  | .inl l => StackPhaseLink.code inner (BitPairFrameTM.instructions l)
  | .inr (.inl l) => StackPhaseLink.code outer (BitPairFrameTM.instructions l)
  | .inr (.inr false) => .load (fun _ => .inr none) (.goto fun _ => .inr (.inl .readLeft))
  | .inr (.inr true) => .halt

def machine : FinTM2 where
  K := Stack
  Γ := Alphabet
  Λ := Label
  σ := Register
  k₀ := .inl .left
  k₁ := .inl .left
  main := .inl .readLeft
  initialState := .inl none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

def kept (history : List Bool) : Tapes := fun | .inl _ => [] | .inr _ => history

noncomputable def start (word tape history : List Bool) : Cfg :=
  StackPhaseLink.image inner (kept history) (BitPairFrameTM.start word tape)

def finalTapes (code : List Bool) : Tapes := fun | .inl .left => code | _ => []

def final (code : List Bool) : Cfg := ⟨none, .inr none, finalTapes code⟩

def timeBound (word tape history : Nat) := 9 * word + 5 * tape + 2 * history + 15

end NPOracle.SATNestedFrameTM
