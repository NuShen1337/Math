import Theoretical.Tiling.TilingKeyTestTMModel
import Theoretical.Machines.Core.StackCopyTM
import Theoretical.Machines.Core.StackClearTM
import Theoretical.Machines.Core.StackRunSize

namespace NPOracle.GridTiling.TilingKeyRowTM

open Turing

def bounds : List TilingLegalTM.Bound := [.side, .previous, .one]
def wireSlots : List FormulaWireBlockTM.Stack := [.mask, .savedMask, .index, .savedIndex, .reversed, .output, .bound, .cut]
def spliceSlots : List FormulaSpliceTM.Stack :=
  [.pattern, .argument .first, .argument .second, .argument .third, .saved, .reversed, .output]
def comparisonSlots : List TilingComparisonTM.Stack :=
  [.bits .raw, .bits .saved, .bits .scratch, .count .base, .count .pivot, .count .width,
    .count .wire, .count .scratch, .reversed, .output]
def legalSlots : List TilingLegalTM.Stack :=
  (bounds.map (fun b => .inl (.word b))) ++
    [.inl .scratch, .inl .width, .inl .savedWidth, .inl .corner, .inl .reversed, .inl .output] ++
    comparisonSlots.map .inr
def edgeSlots : List TilingEdgeTM.Stack :=
  legalSlots.map .legal ++ [.parity .width, .parity .savedWidth, .parity .index, .parity .savedIndex,
    .parity .reversed, .parity .output]
def predecessorSlots : List TilingPredecessorTM.Stack :=
  wireSlots.map .borrow ++ wireSlots.map .atom ++ spliceSlots.map .splice
def addressSlots : List TilingKeyAddressTM.Stack :=
  edgeSlots.map .edge ++ predecessorSlots.map .previous ++ spliceSlots.map .splice
def inputSlots : List TilingKeyInputTM.Stack := [.position, .saved] ++ addressSlots.map .key
def agreementSlots : List TilingAgreementTM.Stack := [.body] ++ wireSlots.map .atom ++ spliceSlots.map .splice
def bankSlots : List TilingKeyTestTM.Stack := inputSlots.map .key ++ agreementSlots.map .agreement

inductive Count where
  | width | position | slot
  deriving DecidableEq

instance : Fintype Count := Fintype.ofList [.width, .position, .slot] (by intro c; cases c <;> simp)

inductive Stack where
  | bank (k : TilingKeyTestTM.Stack)
  | width | position | slot | remaining
  | word (b : TilingLegalTM.Bound)
  | savedCount | savedWord | reversed | output
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .bank k => TilingKeyTestTM.Alphabet k
  | .width | .position | .slot | .remaining | .savedCount => Unit
  | _ => Bool

inductive Label where
  | next
  | copyCount (c : Count) (l : StackCopyTM.Label)
  | afterCount (c : Count)
  | copyWord (b : TilingLegalTM.Bound) (l : StackCopyTM.Label)
  | afterWord (b : TilingLegalTM.Bound)
  | key (l : TilingKeyTestTM.Label)
  | drain | clear (l : StackClearTM.Label bankSlots) | advance | finish
  deriving DecidableEq, Fintype

abbrev Register := TilingKeyTestTM.Register ⊕ (Option Unit ⊕ (Option Bool ⊕ Bool))
abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Tapes := (k : Stack) → List (Alphabet k)

def Count.source : Count → Stack
  | .width => .width
  | .position => .position
  | .slot => .slot

def Count.target : Count → Stack
  | .width => .bank (.key TilingKeyInputTM.width)
  | .position => .bank (.key .position)
  | .slot => .bank (.agreement (.atom .index))

def Count.mapStack (c : Count) : StackCopyTM.Stack → Stack
  | .source => c.source
  | .scratch => .savedCount
  | .target => c.target

def countPhase (c : Count) :
    StackPhaseLink.Phase (StackCopyTM.Alphabet Unit) StackCopyTM.Label (Option Unit) Alphabet Label Register where
  slot := c.mapStack
  alphabet k := by cases c <;> cases k <;> rfl
  load := Sum.elim (fun _ => none) (Sum.elim id fun _ => none)
  save := fun x => .inr (.inl x)
  label := .copyCount c
  stop := .afterCount c

def wordTarget (b : TilingLegalTM.Bound) : Stack :=
  .bank (.key (.key (.edge (.legal (.inl (.word b))))))

def wordPhase (b : TilingLegalTM.Bound) :
    StackPhaseLink.Phase (StackCopyTM.Alphabet Bool) StackCopyTM.Label (Option Bool) Alphabet Label Register where
  slot
    | .source => .word b
    | .scratch => .savedWord
    | .target => wordTarget b
  alphabet k := by cases k <;> rfl
  load := Sum.elim (fun _ => none) (Sum.elim (fun _ => none) (Sum.elim id fun _ => none))
  save := fun x => .inr (.inr (.inl x))
  label := .copyWord b
  stop := .afterWord b

def keyRegister : TilingKeyTestTM.Register := .inl (.inr false)
def clearRegister : Register := .inr (.inr (.inr false))

def keyPhase :
    StackPhaseLink.Phase TilingKeyTestTM.Alphabet TilingKeyTestTM.Label TilingKeyTestTM.Register
      Alphabet Label Register where
  slot := .bank
  alphabet _ := rfl
  load := Sum.elim id fun _ => keyRegister
  save := .inl
  label := .key
  stop := .drain

def clearPhase :
    StackPhaseLink.Phase TilingKeyTestTM.Alphabet (StackClearTM.Label bankSlots) Bool Alphabet Label Register where
  slot := .bank
  alphabet _ := rfl
  load := Sum.elim (fun _ => false) (Sum.elim (fun _ => false) (Sum.elim (fun _ => false) id))
  save := fun b => .inr (.inr (.inr b))
  label := .clear
  stop := .advance

def jump (r : Register) (l : Label) : Code := .load (fun _ => r) (.goto fun _ => l)

def beginCount (c : Count) : Code := jump (.inr (.inl none)) (.copyCount c .save)
def beginWord (b : TilingLegalTM.Bound) : Code := jump (.inr (.inr (.inl none))) (.copyWord b .save)
def beginKey (m : Matching) (col : Bool) : Code :=
  .push (.bank (.key (.key (.previous (.atom .mask))))) (fun _ => some true)
    (.push (.bank (.agreement (.atom .mask))) (fun _ => some true)
      (.push (.bank (.key (.key (.edge (.legal (.inl .corner)))))) (fun _ => false)
        (jump (.inl keyRegister) (.key (.key (.copyWidth m col))))))

def savedBit : Register → Option Bool :=
  Sum.elim (fun _ => none) (Sum.elim (fun _ => none) (Sum.elim id fun _ => none))

def readBit (k : Stack) (h : Alphabet k = Bool) (yes no : Code) : Code :=
  .pop k (fun _ b => .inr (.inr (.inl (b.map (cast h))))) (.branch (fun r => (savedBit r).isSome) yes no)

def keyOutput : Stack := .bank (.agreement (.splice .output))

def instructions (m : Matching) (col : Bool) : Label → Code
  | .next => .peek .remaining (fun _ x => .inr (.inl x)) (.branch
      (Sum.elim (fun _ => false) (Sum.elim Option.isSome fun _ => false))
      (beginCount .width) (jump clearRegister .finish))
  | .copyCount c l => StackPhaseLink.code (countPhase c) (StackCopyTM.instructions l)
  | .afterCount .width => beginCount .position
  | .afterCount .position => beginCount .slot
  | .afterCount .slot => beginWord .side
  | .copyWord b l => StackPhaseLink.code (wordPhase b) (StackCopyTM.instructions l)
  | .afterWord .side => beginWord .previous
  | .afterWord .previous => beginWord .one
  | .afterWord .one => beginKey m col
  | .key l => StackPhaseLink.code keyPhase (TilingKeyTestTM.instructions l)
  | .drain => readBit keyOutput rfl (.push .reversed (fun r => (savedBit r).getD false)
      (jump clearRegister .drain)) (jump clearRegister (.clear 0))
  | .clear l => StackPhaseLink.code clearPhase (StackClearTM.instructions bankSlots l)
  | .advance => .pop .remaining (fun r _ => r) (.push .position (fun _ => ())
      (.push .slot (fun _ => ()) (jump clearRegister .next)))
  | .finish => readBit .reversed rfl (.push .output (fun r => (savedBit r).getD false)
      (jump clearRegister .finish)) (.load (fun _ => clearRegister) .halt)

def machine (m : Matching) (col : Bool) : FinTM2 where
  K := Stack
  k₀ := .width
  k₁ := .output
  Γ := Alphabet
  Λ := Label
  main := .next
  σ := Register
  initialState := clearRegister
  Γk₀Fin := inferInstanceAs (Fintype Unit)
  m := instructions m col

structure Work where
  width : List Unit := []
  position : List Unit := []
  slot : List Unit := []
  remaining : List Unit := []
  words : TilingLegalTM.Bound → List Bool := fun _ => []
  savedCount : List Unit := []
  savedWord : List Bool := []
  reversed : List Bool := []
  output : List Bool := []

def tapes (work : Work) (bank : (k : TilingKeyTestTM.Stack) → List (TilingKeyTestTM.Alphabet k)) : Tapes
  | .bank k => bank k
  | .width => work.width
  | .position => work.position
  | .slot => work.slot
  | .remaining => work.remaining
  | .word b => work.words b
  | .savedCount => work.savedCount
  | .savedWord => work.savedWord
  | .reversed => work.reversed
  | .output => work.output

def start (w q : Nat) (words : TilingLegalTM.Bound → List Bool) : Cfg :=
  ⟨some .next, clearRegister, tapes
    { width := List.replicate w (), remaining := List.replicate w (), slot := List.replicate q (), words }
    (fun _ => [])⟩

def bankBound (w cap : Nat) : Nat :=
  w + cap + 2 + TilingKeyTestTM.timeBound w cap * StackRunSize.machineBound TilingKeyTestTM.machine

def iterationBound (w cap : Nat) : Nat :=
  (2*(5*w+cap+6)+7) + TilingKeyTestTM.timeBound w cap + (bankBound w cap+1) +
    (bankSlots.length*(bankBound w cap+1)+1) + 1

def timeBound (w q : Nat) : Nat := w * iterationBound w (q+w) + (w * bankBound w (q+w)+2)

def firstKeyWire (w : Nat) (m : Matching) (col : Bool) : Nat :=
  w+w+3+(matchingSlots m).val*(1+(w+w))+TilingKeyAddressTM.indexBase w col

end NPOracle.GridTiling.TilingKeyRowTM
