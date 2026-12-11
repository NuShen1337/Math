import Theoretical.Tiling.TilingFeatureBlockTMModel
import Theoretical.Tiling.TilingSignWordModel

namespace NPOracle.GridTiling.TilingAllFeaturesTM

open Turing

inductive Group where
  | realMark
  | matching (m : Matching)
  deriving DecidableEq, Fintype

inductive Stack where
  | realMark (k : TilingFeatureMarkerTM.Stack)
  | matching (m : Matching) (k : TilingFeatureBlockTM.Stack)
  | reversed | output
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .realMark k => TilingFeatureMarkerTM.Alphabet k
  | .matching _ k => TilingFeatureBlockTM.Alphabet k
  | .reversed | .output => Bool

inductive Label where
  | realMark (l : TilingFeatureMarkerTM.Label)
  | matching (m : Matching) (l : TilingFeatureBlockTM.Label)
  | drain (g : Group)
  | finish
  deriving DecidableEq, Fintype

abbrev Register := TilingFeatureMarkerTM.Register ⊕ (TilingFeatureBlockTM.Register ⊕ Option Bool)
abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Tapes := (k : Stack) → List (Alphabet k)

def markerRegister : TilingFeatureMarkerTM.Register := .inl (.inl none)
def matchingRegister : TilingFeatureBlockTM.Register := .inl markerRegister

def realPhase : StackPhaseLink.Phase TilingFeatureMarkerTM.Alphabet TilingFeatureMarkerTM.Label
    TilingFeatureMarkerTM.Register Alphabet Label Register where
  slot := .realMark
  alphabet _ := rfl
  load := Sum.elim id (fun _ => markerRegister)
  save := .inl
  label := .realMark
  stop := .drain .realMark

def matchingPhase (m : Matching) : StackPhaseLink.Phase TilingFeatureBlockTM.Alphabet TilingFeatureBlockTM.Label
    TilingFeatureBlockTM.Register Alphabet Label Register where
  slot := .matching m
  alphabet _ := rfl
  load := Sum.elim (fun _ => matchingRegister) (Sum.elim id (fun _ => matchingRegister))
  save := fun r => .inr (.inl r)
  label := .matching m
  stop := .drain (.matching m)

def enterMatching (m : Matching) : Code :=
  .load (fun _ => .inr (.inl matchingRegister)) (.goto fun _ => .matching m (TilingFeatureBlockTM.main m))

def Group.next : Group → Code
  | .realMark => enterMatching (false, false)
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

def main : Label := .realMark (.body (.edge TilingFeatureMarkerTM.Marker.real.job false (.head ⟨(false,false), false⟩)))

def instructions : Label → Code
  | .realMark l => StackPhaseLink.code realPhase (TilingFeatureMarkerTM.instructions l)
  | .matching m l => StackPhaseLink.code (matchingPhase m) (TilingFeatureBlockTM.instructions m l)
  | .drain .realMark => drain .realMark (.realMark (.agreement (.splice .output))) rfl
  | .drain (.matching m) => drain (.matching m) (.matching m .output) rfl
  | .finish => readBit .reversed rfl (.push .output (fun r => (savedBit r).getD false)
      (.load (fun _ => .inr (.inr none)) (.goto fun _ => .finish))) (.load (fun _ => .inr (.inr none)) .halt)

def machine : FinTM2 where
  K := Stack
  k₀ := .realMark (.body (.edge false (.legal (.inl (.word .side)))))
  k₁ := .output
  Γ := Alphabet
  Λ := Label
  main := main
  σ := Register
  initialState := .inl markerRegister
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

structure Frame where
  realMark : TilingFeatureMarkerTM.Cfg
  matching : Matching → TilingFeatureBlockTM.Cfg
  reversed : List Bool := []
  output : List Bool := []

def tapes (s : Frame) : Tapes
  | .realMark k => s.realMark.stk k
  | .matching m k => (s.matching m).stk k
  | .reversed => s.reversed
  | .output => s.output

def start (w d : Nat) (words : TilingLegalTM.Bound → List Bool) : Cfg :=
  ⟨some main, .inl markerRegister, tapes
    ⟨TilingFeatureMarkerTM.start .real w (TilingFeatureMarkerTM.slotWire w d .real) words,
      fun m => TilingFeatureBlockTM.start m w d words, [], []⟩⟩

def featurePayload {w d : Nat} (T : Instance w d) : List Bool :=
  (List.finRange (Fintype.card (Feature w))).flatMap (TilingFormulaEncoding.featureTests T)

def realBits {w d : Nat} (T : Instance w d) : List Bool :=
  TilingFormulaEncoding.featureTests T (TilingFeatureMarkerTM.slot w d .real)

def realCost {w d : Nat} (T : Instance w d) : Nat :=
  TilingFeatureMarkerTM.timeBound w (TilingFeatureMarkerTM.slotWire w d .real) +
    ((realBits T).length+1)

def matchCost {w d : Nat} (T : Instance w d) (m : Matching) : Nat :=
  TilingFeatureBlockTM.timeBound m w d (TilingFeatureBlockTM.matchingPayload T m).length +
    ((TilingFeatureBlockTM.matchingPayload T m).length+1)

def scanClock {w d : Nat} (T : Instance w d) : Nat :=
  realCost T + (matchCost T (false,false) + matchCost T (false,true)) +
    (matchCost T (true,false) + matchCost T (true,true))

def timeBound {w d : Nat} (T : Instance w d) : Nat := scanClock T + ((featurePayload T).length+1)

end NPOracle.GridTiling.TilingAllFeaturesTM
