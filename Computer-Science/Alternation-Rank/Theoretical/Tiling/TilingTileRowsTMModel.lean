import Theoretical.Machines.Core.StackSnapshotTMModel
import Theoretical.Machines.Core.StackClearTMModel
import Theoretical.Machines.Core.StackRunSizeModel
import Theoretical.Tiling.TilingPayloadCells
import Theoretical.Tiling.TilingTileAdvanceTMModel

namespace NPOracle.GridTiling.TilingTileRowsTM

open Turing

noncomputable section

abbrev PayloadStack := TilingTilePayloadTM.Stack
abbrev SnapshotStack := StackSnapshotTM.Stack PayloadStack

/-- Use one fixed enumeration of the finite tape alphabet indices for copying
and clearing. The proofs depend only on its coverage and lack of duplicates. -/
def bankSlots : List PayloadStack := Finset.univ.toList

inductive Stack where
  | seed (k : PayloadStack) | scratch (k : PayloadStack) | work (k : PayloadStack)
  | remaining | untilCorner | reversed | output
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .seed k | .scratch k | .work k => TilingTilePayloadTM.Alphabet k
  | .remaining | .untilCorner => Unit
  | .reversed | .output => Option Bool

inductive Label where
  | snapshot (l : StackSnapshotTM.Label bankSlots)
  | enterPayload | payload (l : TilingTilePayloadTM.Label) | drain
  | clear (l : StackClearTM.Label bankSlots)
  | enterAdvance | advance | afterAdvance | finish
  deriving DecidableEq, Fintype

abbrev SnapRegister := StackSnapshotTM.Register TilingTilePayloadTM.Alphabet
abbrev Register := SnapRegister ⊕ (TilingTilePayloadTM.Register ⊕ (Bool ⊕ (TilingTileAdvanceTM.Register ⊕ Option (Option Bool))))
abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Bank := TilingTilePayloadTM.Tapes
abbrev Tapes := (k : Stack) → List (Alphabet k)

def snapSlot : SnapshotStack → Stack
  | .source k => .seed k
  | .scratch k => .scratch k
  | .target k => .work k

def advanceSlot : TilingTileAdvanceTM.Stack → Stack
  | .seed k => .seed k
  | .remaining => .remaining
  | .untilCorner => .untilCorner

def snapshotPhase : StackPhaseLink.Phase (StackSnapshotTM.Alphabet TilingTilePayloadTM.Alphabet)
    (StackSnapshotTM.Label bankSlots) SnapRegister Alphabet Label Register where
  slot := snapSlot
  alphabet k := by cases k <;> rfl
  load := Sum.elim id fun _ => none
  save := .inl
  label := .snapshot
  stop := .enterPayload

def payloadInitial : TilingTilePayloadTM.Register := .inl none

def payloadPhase : StackPhaseLink.Phase TilingTilePayloadTM.Alphabet TilingTilePayloadTM.Label
    TilingTilePayloadTM.Register Alphabet Label Register where
  slot := .work
  alphabet _ := rfl
  load := Sum.elim (fun _ => payloadInitial) (Sum.elim id fun _ => payloadInitial)
  save := fun r => .inr (.inl r)
  label := .payload
  stop := .drain

def clearPhase : StackPhaseLink.Phase TilingTilePayloadTM.Alphabet (StackClearTM.Label bankSlots) Bool Alphabet Label Register where
  slot := .work
  alphabet _ := rfl
  load := Sum.elim (fun _ => false) (Sum.elim (fun _ => false) (Sum.elim id fun _ => false))
  save := fun r => .inr (.inr (.inl r))
  label := .clear
  stop := .enterAdvance

def advancePhase : StackPhaseLink.Phase TilingTileAdvanceTM.Alphabet Unit TilingTileAdvanceTM.Register Alphabet Label Register where
  slot := advanceSlot
  alphabet k := by cases k <;> rfl
  load := Sum.elim (fun _ => {}) (Sum.elim (fun _ => {}) (Sum.elim (fun _ => {}) (Sum.elim id fun _ => {})))
  save := fun r => .inr (.inr (.inr (.inl r)))
  label := fun _ => .advance
  stop := .afterAdvance

def token (r : Register) : Option (Option Bool) :=
  Sum.elim (fun _ => none) (Sum.elim (fun _ => none) (Sum.elim (fun _ => none) (Sum.elim (fun _ => none) id))) r

def savedToken (x : Option (Option Bool)) : Register := .inr (.inr (.inr (.inr x)))

def jump (r : Register) (l : Label) : Code := .load (fun _ => r) (.goto fun _ => l)

def instructions : Label → Code
  | .snapshot l => StackPhaseLink.code snapshotPhase (StackSnapshotTM.instructions bankSlots l)
  | .enterPayload => jump (.inr (.inl payloadInitial)) (.payload (.legal .start))
  | .payload l => StackPhaseLink.code payloadPhase (TilingTilePayloadTM.instructions l)
  | .drain => .pop (.work .output) (fun _ x => savedToken x) (.branch (fun r => (token r).isSome)
      (.push .reversed (fun r => (token r).getD none) (jump (savedToken none) .drain))
      (jump (.inr (.inr (.inl false))) (.clear 0)))
  | .clear l => StackPhaseLink.code clearPhase (StackClearTM.instructions bankSlots l)
  | .enterAdvance => jump (advancePhase.save {}) .advance
  | .advance => StackPhaseLink.code advancePhase (TilingTileAdvanceTM.instructions ())
  | .afterAdvance =>
    .branch (fun r => (advancePhase.load r).advanced) (jump (.inl none) (.snapshot (0,false))) (jump (savedToken none) .finish)
  | .finish => .pop .reversed (fun _ x => savedToken x) (.branch (fun r => (token r).isSome)
      (.push .output (fun r => (token r).getD none) (jump (savedToken none) .finish)) (.load (fun _ => savedToken none) .halt))

def machine : FinTM2 where
  K := Stack
  k₀ := .seed (.legal (.inl (.word .side)))
  k₁ := .output
  Γ := Alphabet
  Λ := Label
  main := .snapshot (0,false)
  σ := Register
  initialState := .inl none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

structure Frame where
  seed : Bank
  work : Bank := fun _ => []
  scratch : Bank := fun _ => []
  remaining : List Unit := []
  untilCorner : List Unit := []
  reversed : List (Option Bool) := []
  output : List (Option Bool) := []

def tapes (s : Frame) : Tapes
  | .seed k => s.seed k
  | .work k => s.work k
  | .scratch k => s.scratch k
  | .remaining => s.remaining
  | .untilCorner => s.untilCorner
  | .reversed => s.reversed
  | .output => s.output

def ready (l : Label) (r : Register) (s : Frame) : Cfg := ⟨some l, r, tapes s⟩

def startFrame {w d : Nat} (T : Instance w d) (tile : Fin d) (words : TilingLegalTM.Bound → List Bool) : Frame :=
  { seed := (TilingTilePayloadTM.start T tile words).stk
    remaining := List.replicate (d-tile.val-1) ()
    untilCorner := List.replicate (T.cornerTile.val-tile.val) () }

def start {w d : Nat} (T : Instance w d) (tile : Fin d) (words : TilingLegalTM.Bound → List Bool) : Cfg :=
  ready (.snapshot (0,false)) (.inl none) (startFrame T tile words)

def firstTile {w d : Nat} (T : Instance w d) : Fin d := ⟨0, Nat.zero_lt_of_lt T.cornerTile.isLt⟩

def rowsFrom {w d : Nat} (T : Instance w d) (i : Nat) : List (Option Bool) :=
  ((List.finRange d).drop i).flatMap fun tile => (TilingTilePayloadTM.row T tile).marked

def cycleBound (seedBound rowBound workBound : Nat) : Nat :=
  (bankSlots.length*(2*(seedBound+1))+1+1) + rowBound + (workBound+1) +
    (bankSlots.length*(workBound+1)+1) + 3

def workBound (seedBound tileClock : Nat) : Nat :=
  seedBound + tileClock * StackRunSize.machineBound TilingTilePayloadTM.machine

end

end NPOracle.GridTiling.TilingTileRowsTM
