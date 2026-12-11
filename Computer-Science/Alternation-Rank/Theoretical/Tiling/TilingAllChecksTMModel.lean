import Theoretical.Tiling.TilingIdentityChecksTMModel
import Theoretical.Tiling.TilingMatchingBlockTMModel
import Theoretical.Tiling.TilingSignWordModel

namespace NPOracle.GridTiling.TilingAllChecksTM

open Turing

inductive Group where
  | identity
  | matching (m : Matching)
  deriving DecidableEq, Fintype

inductive Stack where
  | identity (k : TilingIdentityChecksTM.Stack)
  | matching (m : Matching) (k : TilingMatchingBlockTM.Stack)
  | reversed | output
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .identity k => TilingIdentityChecksTM.Alphabet k
  | .matching _ k => TilingMatchingBlockTM.Alphabet k
  | .reversed | .output => Bool

inductive Label where
  | identity (l : TilingIdentityChecksTM.Label)
  | matching (m : Matching) (l : TilingMatchingBlockTM.Label)
  | drain (g : Group)
  | finish
  deriving DecidableEq, Fintype

abbrev Register := TilingIdentityChecksTM.Register ⊕ (TilingMatchingBlockTM.Register ⊕ Option Bool)
abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Tapes := (k : Stack) → List (Alphabet k)

def identityPhase :
    StackPhaseLink.Phase TilingIdentityChecksTM.Alphabet TilingIdentityChecksTM.Label
      TilingIdentityChecksTM.Register Alphabet Label Register where
  slot := .identity
  alphabet _ := rfl
  load := Sum.elim id (fun _ => .inr (some false))
  save := .inl
  label := .identity
  stop := .drain .identity

def matchingPhase (m : Matching) :
    StackPhaseLink.Phase TilingMatchingBlockTM.Alphabet TilingMatchingBlockTM.Label
      TilingMatchingBlockTM.Register Alphabet Label Register where
  slot := .matching m
  alphabet _ := rfl
  load := Sum.elim (fun _ => .inl none) (Sum.elim id (fun _ => .inl none))
  save := fun r => .inr (.inl r)
  label := .matching m
  stop := .drain (.matching m)

def Group.slot : Group → Stack
  | .identity => .identity (.stream .output)
  | .matching m => .matching m (.checks (.stream .output))

def enterMatching (m : Matching) : Code :=
  .load (fun _ => .inr (.inl (.inl none))) (.goto fun _ => .matching m (.edge m false (.head ⟨m, false⟩)))

def Group.next : Group → Code
  | .identity => enterMatching (false, false)
  | .matching (false, false) => enterMatching (false, true)
  | .matching (false, true) => enterMatching (true, false)
  | .matching (true, false) => enterMatching (true, true)
  | .matching (true, true) => .load (fun _ => .inr (.inr none)) (.goto fun _ => .finish)

def savedBit : Register → Option Bool := Sum.elim (fun _ => none) (Sum.elim (fun _ => none) id)

def readBit (k : Stack) (h : Alphabet k = Bool) (yes no : Code) : Code :=
  .pop k (fun _ b => .inr (.inr (b.map (cast h)))) (.branch (fun r => (savedBit r).isSome) yes no)

def drain (g : Group) (k : Stack) (h : Alphabet k = Bool) : Code :=
  readBit k h (.push .reversed (fun r => (savedBit r).getD false)
    (.load (fun _ => .inr (.inr none)) (.goto fun _ => .drain g))) g.next

def instructions : Label → Code
  | .identity l => StackPhaseLink.code identityPhase (TilingIdentityChecksTM.instructions l)
  | .matching m l => StackPhaseLink.code (matchingPhase m) (TilingMatchingBlockTM.instructions l)
  | .drain .identity => drain .identity (.identity (.stream .output)) rfl
  | .drain (.matching m) => drain (.matching m) (.matching m (.checks (.stream .output))) rfl
  | .finish =>
    readBit .reversed rfl (.push .output (fun r => (savedBit r).getD false)
      (.load (fun _ => .inr (.inr none)) (.goto fun _ => .finish))) (.load (fun _ => .inr (.inr none)) .halt)

def machine : FinTM2 where
  K := Stack
  k₀ := .matching (false, false) (.checks (.schedule (.pair .rules)))
  k₁ := .output
  Γ := Alphabet
  Λ := Label
  main := .identity (.flags (.emit .after))
  σ := Register
  initialState := .inl (.inr (some false))
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

structure TapesFrame where
  identity : TilingIdentityChecksTM.Cfg
  matching : Matching → TilingMatchingBlockTM.Cfg
  reversed : List Bool := []
  output : List Bool := []

def tapes (frame : TapesFrame) : Tapes
  | .identity k => frame.identity.stk k
  | .matching m k => (frame.matching m).stk k
  | .reversed => frame.reversed
  | .output => frame.output

def start {w d : Nat} (T : Instance w d) (tile : Fin d) (words : TilingLegalTM.Bound → List Bool) : Cfg :=
  ⟨some (.identity (.flags (.emit .after))), .inl (.inr (some false)), tapes
    ⟨TilingIdentityChecksTM.start tile.val (d-tile.val-1) (TilingIdentityChecksTM.initialWire w),
      fun m => TilingMatchingBlockTM.start T m tile [] words, [], []⟩⟩

def timeBound (w d length : Nat) : Nat :=
  TilingIdentityChecksTM.timeBound d (TilingIdentityChecksTM.initialWire w) +
    (TilingSignWord.matchingOrder.map (TilingMatchingBlockTM.timeBound w d)).sum + 2*length + 6

def checkPayload {w d : Nat} (T : Instance w d) (tile : Fin d) : List Bool :=
  (List.finRange (Fintype.card (Check d))).flatMap (TilingFormulaEncoding.checkTests T tile)

end NPOracle.GridTiling.TilingAllChecksTM
