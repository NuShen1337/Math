import Theoretical.Machines.Core.StackBlockLink
import Theoretical.Tiling.TilingComparisonTMModel

namespace NPOracle.GridTiling.TilingLegalTM

open Turing ThresholdEncoding

inductive Bound where
  | side | previous | one
  deriving DecidableEq

instance : Fintype Bound := Fintype.ofList [.side, .previous, .one] (by intro k; cases k <;> simp)

inductive Call where
  | rowInside | colInside | rowFirst | rowLast | colFirst | colLast
  deriving DecidableEq

instance : Fintype Call := Fintype.ofList [.rowInside, .colInside, .rowFirst, .rowLast, .colFirst, .colLast]
  (by intro k; cases k <;> simp)

def Call.bound : Call → Bound
  | .rowInside | .colInside => .side
  | .rowFirst | .colFirst => .one
  | .rowLast | .colLast => .previous

def Call.column : Call → Bool
  | .colInside | .colFirst | .colLast => true
  | _ => false

def Call.next : Call → Option Call
  | .rowInside => some .colInside
  | .colInside => some .rowFirst
  | .rowFirst => some .rowLast
  | .rowLast => some .colFirst
  | .colFirst => some .colLast
  | .colLast => none

def orPair : List Bool := TilingComparisonTM.orHeader ++ unary 2
def negTag : List Bool := [false, true, true]

def Call.bridge : Call → List Bool
  | .colInside => orPair ++ negTag ++ TilingComparisonTM.pairHeader ++ orPair
  | .rowFirst | .colFirst => negTag
  | .rowLast => orPair
  | _ => []

inductive Control where
  | word (b : Bound) | scratch | width | savedWidth | corner | reversed | output
  deriving DecidableEq, Fintype

abbrev ControlAlphabet : Control → Type
  | .width | .savedWidth => Unit
  | _ => Bool

abbrev Stack := Control ⊕ TilingComparisonTM.Stack
abbrev Alphabet := StackBlockLink.Alphabet ControlAlphabet TilingComparisonTM.Alphabet

inductive Label where
  | start | prepare (c : Call) | copyWord (c : Call) | restoreWord (c : Call)
  | copyWidth (c : Call) | restoreWidth (c : Call)
  | compare (c : Call) (l : TilingComparisonTM.Label)
  | drain (c : Call) | clearRaw (c : Call) | clearBase (c : Call) | after (c : Call)
  | reverseOutput
  deriving DecidableEq, Fintype

abbrev Register := Option Bool
abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Cfg := TM2.Cfg Alphabet Label Register

def jump (l : Label) : Code := .load (fun _ => none) (.goto fun _ => l)

def emit : List Bool → Code → Code
  | [], rest => rest
  | b :: bs, rest => .push (.inl .reversed) (fun _ => b) (emit bs rest)

def readBit (k : Stack) (isBit : Alphabet k = Bool) (yes no : Code) : Code :=
  .pop k (fun _ v => v.map (cast isBit)) (.branch Option.isSome yes no)

def readUnit (k : Stack) (yes no : Code) : Code :=
  .pop k (fun _ v => v.map (fun _ => true)) (.branch Option.isSome yes no)

def instructions : Label → Code
  | .start => emit (TilingComparisonTM.pairHeader ++ TilingComparisonTM.pairHeader) (jump (.prepare .rowInside))
  | .prepare c => .peek (.inl .width) (fun _ v => v.map (fun _ => true))
      (.branch (fun r => c.bound == .one && r.isNone)
        (emit TilingComparisonTM.trueBits (jump (.after c))) (jump (.copyWord c)))
  | .copyWord c => readBit (.inl (.word c.bound)) rfl
      (.push (.inl .scratch) (Option.getD · false) (jump (.copyWord c))) (jump (.restoreWord c))
  | .restoreWord c => readBit (.inl .scratch) rfl
      (.push (.inl (.word c.bound)) (Option.getD · false)
        (.push (.inr (.bits .raw)) (Option.getD · false) (jump (.restoreWord c))))
      (jump (if c.column then .copyWidth c else .compare c .start))
  | .copyWidth c => readUnit (.inl .width)
      (.push (.inl .savedWidth) (fun _ => ())
        (.push (.inr (.count .base)) (fun _ => ()) (jump (.copyWidth c)))) (jump (.restoreWidth c))
  | .restoreWidth c => readUnit (.inl .savedWidth)
      (.push (.inl .width) (fun _ => ()) (jump (.restoreWidth c))) (jump (.compare c .start))
  | .compare c l => StackBlockLink.code (.compare c) (.drain c) (TilingComparisonTM.instructions l)
  | .drain c => readBit (.inr .output) rfl
      (.push (.inl .reversed) (Option.getD · false) (jump (.drain c))) (jump (.clearRaw c))
  | .clearRaw c => readUnit (.inr (.bits .raw)) (jump (.clearRaw c)) (jump (.clearBase c))
  | .clearBase c => readUnit (.inr (.count .base)) (jump (.clearBase c)) (jump (.after c))
  | .after c =>
    match c.next with
    | some c' => emit c.bridge (jump (.prepare c'))
    | none => .peek (.inl .corner) (fun _ v => v)
        (emit [false, false] (.push (.inl .reversed) (Option.getD · false) (jump .reverseOutput)))
  | .reverseOutput => readBit (.inl .reversed) rfl
      (.push (.inl .output) (Option.getD · false) (jump .reverseOutput)) (.load (fun _ => none) .halt)

def machine : FinTM2 where
  K := Stack
  k₀ := .inl (.word .side)
  k₁ := .inl .output
  Γ := Alphabet
  Λ := Label
  main := .start
  σ := Register
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

structure Tapes where
  word : Bound → List Bool := fun _ => []
  scratch : List Bool := []
  width : List Unit := []
  savedWidth : List Unit := []
  corner : List Bool := []
  reversed : List Bool := []
  output : List Bool := []

def controls (s : Tapes) : (k : Control) → List (ControlAlphabet k)
  | .word b => s.word b
  | .scratch => s.scratch
  | .width => s.width
  | .savedWidth => s.savedWidth
  | .corner => s.corner
  | .reversed => s.reversed
  | .output => s.output

def callee (raw : List Bool) (base : Nat) (out : List Bool) :
    (k : TilingComparisonTM.Stack) → List (TilingComparisonTM.Alphabet k)
  | .bits .raw => raw
  | .count .base => List.replicate base ()
  | .output => out
  | _ => []

def config (l : Option Label) (s : Tapes) (raw : List Bool) (base : Nat) (out : List Bool) : Cfg :=
  ⟨l, none, StackBlockLink.stores (controls s) (callee raw base out)⟩

def ready (l : Label) (s : Tapes) (raw : List Bool := []) (base : Nat := 0) (out : List Bool := []) : Cfg :=
  config (some l) s raw base out

def baseTapes (w : Nat) (words : Bound → List Bool) (isCorner : Bool) : Tapes :=
  { word := words, width := List.replicate w (), corner := [isCorner] }

def start (w : Nat) (words : Bound → List Bool) (isCorner : Bool) : Cfg :=
  ready .start (baseTapes w words isCorner)

def result (w : Nat) (words : Bound → List Bool) (isCorner : Bool) : List Bool :=
  let comp (c : Call) :=
    if c.bound == .one && w == 0 then TilingComparisonTM.trueBits
    else TilingComparisonTM.comparisonBits (if c.column then w else 0) (words c.bound)
  TilingComparisonTM.pairHeader ++ TilingComparisonTM.pairHeader ++
    comp .rowInside ++ comp .colInside ++ Call.bridge .colInside ++
    comp .rowFirst ++ Call.bridge .rowFirst ++ comp .rowLast ++ Call.bridge .rowLast ++
    comp .colFirst ++ Call.bridge .colFirst ++ comp .colLast ++ TilingFormulaEncoding.literal isCorner

def final (w : Nat) (words : Bound → List Bool) (isCorner : Bool) : Cfg :=
  config none { baseTapes w words isCorner with output := result w words isCorner } [] 0 []

def timeBound (w : Nat) : Nat := 2000 * (w + 1) ^ 3

end NPOracle.GridTiling.TilingLegalTM
