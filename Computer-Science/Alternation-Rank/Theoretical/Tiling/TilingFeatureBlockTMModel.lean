import Theoretical.Tiling.TilingFeatureMarkerTMModel
import Theoretical.Tiling.TilingKeyRowTMModel

namespace NPOracle.GridTiling.TilingFeatureBlockTM

open Turing

inductive Group where
  | presence | row (column : Bool)
  deriving DecidableEq, Fintype

inductive Stack where
  | presence (k : TilingFeatureMarkerTM.Stack)
  | row (column : Bool) (k : TilingKeyRowTM.Stack)
  | reversed | output
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .presence k => TilingFeatureMarkerTM.Alphabet k
  | .row _ k => TilingKeyRowTM.Alphabet k
  | .reversed | .output => Bool

inductive Label where
  | presence (l : TilingFeatureMarkerTM.Label)
  | row (column : Bool) (l : TilingKeyRowTM.Label)
  | drain (g : Group) | finish
  deriving DecidableEq, Fintype

abbrev Register := TilingFeatureMarkerTM.Register ⊕ (TilingKeyRowTM.Register ⊕ Option Bool)
abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Tapes := (k : Stack) → List (Alphabet k)

def presencePhase : StackPhaseLink.Phase TilingFeatureMarkerTM.Alphabet TilingFeatureMarkerTM.Label
    TilingFeatureMarkerTM.Register Alphabet Label Register where
  slot := .presence
  alphabet _ := rfl
  load := Sum.elim id (fun _ => .inl (.inl none))
  save := .inl
  label := .presence
  stop := .drain .presence

def rowPhase (col : Bool) : StackPhaseLink.Phase TilingKeyRowTM.Alphabet TilingKeyRowTM.Label
    TilingKeyRowTM.Register Alphabet Label Register where
  slot := .row col
  alphabet _ := rfl
  load := Sum.elim (fun _ => TilingKeyRowTM.clearRegister)
    (Sum.elim id (fun _ => TilingKeyRowTM.clearRegister))
  save := fun r => .inr (.inl r)
  label := .row col
  stop := .drain (.row col)

def enterRow (col : Bool) : Code :=
  .load (fun _ => .inr (.inl TilingKeyRowTM.clearRegister)) (.goto fun _ => .row col .next)

def Group.next : Group → Code
  | .presence => enterRow false
  | .row false => enterRow true
  | .row true => .load (fun _ => .inr (.inr none)) (.goto fun _ => .finish)

def savedBit : Register → Option Bool := Sum.elim (fun _ => none) (Sum.elim (fun _ => none) id)

def readBit (k : Stack) (h : Alphabet k = Bool) (yes no : Code) : Code :=
  .pop k (fun _ b => .inr (.inr (b.map (cast h)))) (.branch (fun r => (savedBit r).isSome) yes no)

def drain (g : Group) (k : Stack) (h : Alphabet k = Bool) : Code :=
  readBit k h (.push .reversed (fun r => (savedBit r).getD false)
    (.load (fun _ => .inr (.inr none)) (.goto fun _ => .drain g))) g.next

def main (m : Matching) : Label :=
  .presence (.body (.edge (TilingFeatureMarkerTM.Marker.presence m).job false (.head ⟨m, false⟩)))

def presenceRegister : TilingFeatureMarkerTM.Register := .inl (.inl none)

def instructions (m : Matching) : Label → Code
  | .presence l => StackPhaseLink.code presencePhase (TilingFeatureMarkerTM.instructions l)
  | .row col l => StackPhaseLink.code (rowPhase col) (TilingKeyRowTM.instructions m col l)
  | .drain .presence => drain .presence (.presence (.agreement (.splice .output))) rfl
  | .drain (.row col) => drain (.row col) (.row col .output) rfl
  | .finish =>
    readBit .reversed rfl (.push .output (fun r => (savedBit r).getD false)
      (.load (fun _ => .inr (.inr none)) (.goto fun _ => .finish))) (.load (fun _ => .inr (.inr none)) .halt)

def machine (m : Matching) : FinTM2 where
  K := Stack
  k₀ := .row false .width
  k₁ := .output
  Γ := Alphabet
  Λ := Label
  main := main m
  σ := Register
  initialState := .inl presenceRegister
  Γk₀Fin := inferInstanceAs (Fintype Unit)
  m := instructions m

structure Frame where
  presence : TilingFeatureMarkerTM.Cfg
  rows : Bool → TilingKeyRowTM.Cfg
  reversed : List Bool := []
  output : List Bool := []

def tapes (s : Frame) : Tapes
  | .presence k => s.presence.stk k
  | .row col k => (s.rows col).stk k
  | .reversed => s.reversed
  | .output => s.output

def start (m : Matching) (w d : Nat) (words : TilingLegalTM.Bound → List Bool) : Cfg :=
  ⟨some (main m), .inl presenceRegister, tapes
    ⟨TilingFeatureMarkerTM.start (.presence m) w (TilingFeatureMarkerTM.slotWire w d (.presence m)) words,
      fun col => TilingKeyRowTM.start w (TilingKeyRowTM.firstKeyWire w m col) words, [], []⟩⟩

def timeBound (m : Matching) (w d length : Nat) : Nat :=
  TilingFeatureMarkerTM.timeBound w (TilingFeatureMarkerTM.slotWire w d (.presence m)) +
    TilingKeyRowTM.timeBound w (TilingKeyRowTM.firstKeyWire w m false) +
    TilingKeyRowTM.timeBound w (TilingKeyRowTM.firstKeyWire w m true) + 2*length+4

def matchingPayload {w d : Nat} (T : Instance w d) (m : Matching) : List Bool :=
  TilingFormulaEncoding.featureTests T (TilingFeatureMarkerTM.slot w d (.presence m)) ++
    (List.finRange w).flatMap (fun j => TilingFormulaEncoding.featureTests T (TilingKeyTestTM.slot d m false j)) ++
    (List.finRange w).flatMap (fun j => TilingFormulaEncoding.featureTests T (TilingKeyTestTM.slot d m true j))

end NPOracle.GridTiling.TilingFeatureBlockTM
