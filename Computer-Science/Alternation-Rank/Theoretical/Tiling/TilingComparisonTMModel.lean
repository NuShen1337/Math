import Theoretical.Tiling.TilingFormulaEncodingModel
import Mathlib.Tactic.DeriveFintype

namespace NPOracle.GridTiling.TilingComparisonTM

open Turing ThresholdEncoding FormulaWireBlockTM

def orHeader : List Bool := [true, false, true]
def andHeader : List Bool := [true, false, false]
def pairHeader : List Bool := andHeader ++ unary 2
def negativeWireTag := [false, true, true, false, true, false]
def positiveWireTag := [false, true, false]
def trueBits := [false, false, true]
def falseBits := [false, false, false]

def mask (before after : List Bool) : List Mask :=
  before.map some ++ List.replicate (after.length + 1) none

def term (base : Nat) (before : List Bool) (bit : Bool) (after : List Bool) : List Bool :=
  if bit then pairHeader ++ atomBits (base + before.length) (some false) ++ formulaBits base (mask before after)
  else falseBits

def terms (base : Nat) (before : List Bool) : List Bool → List Bool
  | [] => []
  | b :: after => term base before b after ++ terms base (before ++ [b]) after

def comparisonBits (base : Nat) (bound : List Bool) : List Bool :=
  orHeader ++ unary bound.length ++ terms base [] bound

inductive BitStack where
  | raw | saved | scratch
  deriving DecidableEq

instance : Fintype BitStack :=
  Fintype.ofList [.raw, .saved, .scratch] (by intro k; cases k <;> simp)

inductive CountStack where
  | base | pivot | width | wire | scratch
  deriving DecidableEq

instance : Fintype CountStack :=
  Fintype.ofList [.base, .pivot, .width, .wire, .scratch] (by intro k; cases k <;> simp)

inductive Stack where
  | bits (k : BitStack) | count (k : CountStack) | reversed | output
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .bits _ | .reversed | .output => Bool
  | .count _ => Unit

inductive BitPass where
  | header | restoreHeader | prefix | tail | restoreTail | restoreInput
  deriving DecidableEq

instance : Fintype BitPass :=
  Fintype.ofList [.header, .restoreHeader, .prefix, .tail, .restoreTail, .restoreInput]
    (by intro k; cases k <;> simp)

inductive CountPass where
  | baseInit | restoreBaseInit | pivot | restorePivot | width | restoreWidth
  | baseTerm | restoreBaseTerm | wire | restoreWire | clearWire | clearPivot | clearWidth
  deriving DecidableEq

instance : Fintype CountPass := Fintype.ofList
  [.baseInit, .restoreBaseInit, .pivot, .restorePivot, .width, .restoreWidth, .baseTerm, .restoreBaseTerm,
    .wire, .restoreWire, .clearWire, .clearPivot, .clearWidth] (by intro k; cases k <;> simp)

inductive Label where
  | start | scanBits (p : BitPass) | scanCount (p : CountPass)
  | pivot | prefix | nextPrefix | finishTerm | reverseOutput
  deriving DecidableEq, Fintype

def BitPass.src : BitPass → BitStack
  | .header | .tail => .raw
  | .prefix | .restoreInput => .saved
  | .restoreHeader | .restoreTail => .scratch

def BitPass.dst : BitPass → BitStack
  | .header | .prefix | .tail => .scratch
  | .restoreHeader | .restoreTail | .restoreInput => .raw

def BitPass.token : BitPass → List Bool
  | .header => [true]
  | .tail => trueBits
  | _ => []

def BitPass.stopBits : BitPass → List Bool
  | .header => [false]
  | _ => []

def BitPass.counter : BitPass → Option CountStack
  | .header => some .width
  | _ => none

def BitPass.next : BitPass → Label
  | .header => .scanBits .restoreHeader
  | .restoreHeader => .pivot
  | .prefix => .scanCount .baseTerm
  | .tail => .scanBits .restoreTail
  | .restoreTail => .scanCount .clearWire
  | .restoreInput => .scanCount .clearPivot

def CountPass.src : CountPass → CountStack
  | .baseInit | .baseTerm => .base
  | .pivot | .clearPivot => .pivot
  | .width | .clearWidth => .width
  | .wire | .clearWire => .wire
  | _ => .scratch

def CountPass.dst : CountPass → Option CountStack
  | .restoreBaseInit | .restoreBaseTerm => some .base
  | .restorePivot => some .pivot
  | .restoreWidth => some .width
  | .restoreWire => some .wire
  | .clearWire | .clearPivot | .clearWidth => none
  | _ => some .scratch

def CountPass.extra : CountPass → Option CountStack
  | .baseInit => some .pivot
  | .baseTerm => some .wire
  | _ => none

def CountPass.token : CountPass → List Bool
  | .pivot | .width | .wire => [true]
  | _ => []

def CountPass.stopBits : CountPass → List Bool
  | .pivot => [false] ++ andHeader
  | .width | .wire => [false]
  | _ => []

def CountPass.next : CountPass → Label
  | .baseInit => .scanCount .restoreBaseInit
  | .restoreBaseInit => .scanBits .header
  | .pivot => .scanCount .restorePivot
  | .restorePivot => .scanCount .width
  | .width => .scanCount .restoreWidth
  | .restoreWidth => .scanBits .prefix
  | .baseTerm => .scanCount .restoreBaseTerm
  | .restoreBaseTerm => .prefix
  | .wire => .scanCount .restoreWire
  | .restoreWire => .nextPrefix
  | .clearWire => .finishTerm
  | .clearPivot => .scanCount .clearWidth
  | .clearWidth => .reverseOutput

abbrev Register := Option Bool
abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Code := TM2.Stmt Alphabet Label Register

def jump (l : Label) : Code := .load (fun _ => none) (.goto fun _ => l)

def emit : List Bool → Code → Code
  | [], next => next
  | b :: rest, next => .push .reversed (fun _ => b) (emit rest next)

def tick : Option CountStack → Code → Code
  | none, next => next
  | some k, next => .push (.count k) (fun _ => ()) next

def saveBit (dst : BitStack) (next : Code) : Code :=
  .push (.bits dst) (fun r => r.getD false) next

def readBit (src : BitStack) (yes no : Code) : Code :=
  .pop (.bits src) (fun _ b => b) (.branch Option.isSome yes no)

def finish (bit : Bool) : Code :=
  .push (.count .pivot) (fun _ => ()) (.push (.bits .saved) (fun _ => bit) (jump .pivot))

def instructions : Label → Code
  | .start => emit orHeader (jump (.scanCount .baseInit))
  | .scanBits p => readBit p.src
    (saveBit p.dst (tick p.counter (emit p.token (jump (.scanBits p)))))
    (emit p.stopBits (jump p.next))
  | .scanCount p =>
    .pop (.count p.src) (fun _ b => b.map fun _ => false)
      (.branch Option.isSome (tick p.dst (tick p.extra (emit p.token (jump (.scanCount p)))))
        (emit p.stopBits (jump p.next)))
  | .pivot => readBit .raw
    (.branch (fun r => r.getD false)
      (emit (pairHeader ++ negativeWireTag) (jump (.scanCount .pivot)))
      (emit falseBits (finish false)))
    (jump (.scanBits .restoreInput))
  | .prefix => readBit .scratch
    (saveBit .saved (.branch (fun r => r.getD false)
      (emit positiveWireTag (jump (.scanCount .wire)))
      (emit negativeWireTag (jump (.scanCount .wire)))))
    (emit trueBits (jump (.scanBits .tail)))
  | .nextPrefix => .push (.count .wire) (fun _ => ()) (jump .prefix)
  | .finishTerm => finish true
  | .reverseOutput =>
    .pop .reversed (fun _ b => b)
      (.branch Option.isSome (.push .output (fun r => r.getD false) (jump .reverseOutput))
        (.load (fun _ => none) .halt))

def machine : FinTM2 where
  K := Stack
  k₀ := .bits .raw
  k₁ := .output
  Γ := Alphabet
  Λ := Label
  main := .start
  σ := Register
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

structure Tapes where
  bits : BitStack → List Bool := fun _ => []
  count : CountStack → List Unit := fun _ => []
  reversed : List Bool := []
  output : List Bool := []

def config (l : Option Label) (s : Tapes) : Cfg :=
  ⟨l, none, fun k => match k with
    | .bits k => s.bits k | .count k => s.count k | .reversed => s.reversed | .output => s.output⟩

def ready (l : Label) (s : Tapes) : Cfg := config (some l) s

def Tapes.withBits (s : Tapes) (k : BitStack) (xs : List Bool) : Tapes :=
  { s with bits := Function.update s.bits k xs }

def Tapes.withCount (s : Tapes) (k : CountStack) (xs : List Unit) : Tapes :=
  { s with count := Function.update s.count k xs }

def baseTapes (base : Nat) (bound : List Bool) : Tapes :=
  (({} : Tapes).withBits .raw bound).withCount .base (List.replicate base ())

def start (base : Nat) (bound : List Bool) : Cfg := ready .start (baseTapes base bound)

def final (base : Nat) (bound : List Bool) : Cfg :=
  config none { baseTapes base bound with output := comparisonBits base bound }

def timeBound (base width : Nat) : Nat := 52 * (width + 1) ^ 2 * (base + width + 1)

end NPOracle.GridTiling.TilingComparisonTM
