import Theoretical.Machines.Core.ThresholdEncodingModel
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Tactic.DeriveFintype

namespace NPOracle.FormulaWireBlockTM

open Turing ThresholdEncoding

/-- A missing mask entry emits the constant true. A present entry selects
the corresponding wire and gives its polarity. -/
abbrev Mask := Option Bool

def atomBits (wire : Nat) : Mask → List Bool
  | none => [false, false, true]
  | some true => [false, true, false] ++ unary wire
  | some false => [false, true, true, false, true, false] ++ unary wire

def arguments (wire : Nat) : List Mask → List Bool
  | [] => []
  | bit :: rest => atomBits wire bit ++ arguments (wire + 1) rest

def formulaBits (wire : Nat) (mask : List Mask) : List Bool :=
  [true, false, false] ++ unary mask.length ++ arguments wire mask

def atom {q : Nat} (wire : Fin q) : Mask → UnboundedFormula (Fin q)
  | none => .literal true
  | some true => .input wire
  | some false => .neg (.input wire)

def prefixMask {n : Nat} (bound : Fin n → Bool) (pivot : Fin n) : List Mask :=
  List.ofFn fun j => if j < pivot then some (bound j) else none

def borrowMask {n : Nat} (pivot : Fin n) : List Mask :=
  List.ofFn fun j => if pivot < j then some false else none

inductive Stack where
  | mask | savedMask | index | savedIndex | reversed | output | bound | cut
  deriving DecidableEq

instance : Fintype Stack := Fintype.ofList [.mask, .savedMask, .index, .savedIndex, .reversed, .output, .bound, .cut]
  (by intro k; cases k <;> simp)

abbrev Alphabet : Stack → Type
  | .mask | .savedMask => Mask
  | .index | .savedIndex | .cut => Unit
  | .reversed | .output | .bound => Bool

inductive MaskMode where
  | prefix | borrow
  deriving DecidableEq

def MaskMode.entry (mode : MaskMode) (front : Bool) (bit : Bool) : Mask :=
  match mode, front with
  | .prefix, true => some bit
  | .borrow, false => some false
  | _, _ => none

def buildMask (mode : MaskMode) (cut : Nat) (word : List Bool) : List Mask :=
  (word.take cut).map (mode.entry true) ++ (word.drop cut).map (mode.entry false)

inductive Label where
  | begin | arity | restoreMask | field | wire | restoreWire | finish
  | collectFront (mode : MaskMode) | collectBack (mode : MaskMode) | beginMask
  deriving DecidableEq

instance : Fintype Label := Fintype.ofList
  [.begin, .arity, .restoreMask, .field, .wire, .restoreWire, .finish, .beginMask,
    .collectFront .prefix, .collectFront .borrow, .collectBack .prefix, .collectBack .borrow]
  (by intro k; cases k with | collectFront m | collectBack m => cases m <;> simp | _ => simp)

structure Register where
  mask : Option Mask := none
  present : Bool := false
  bit : Option Bool := none
  deriving Fintype

def clear : Register := {}

abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Code := TM2.Stmt Alphabet Label Register

def jump (l : Label) : Code := .load (fun _ => clear) (.goto fun _ => l)

def emit : List Bool → Code → Code
  | [], next => next
  | b :: rest, next => .push .reversed (fun _ => b) (emit rest next)

def indexNext : Code := .push .index (fun _ => ()) (jump .field)

def collect (mode : MaskMode) (front : Bool) (next : Label) : Code :=
  .pop .bound (fun r b => { r with bit := b })
    (.branch (fun r => r.bit.isSome)
      (.push .savedMask (fun r => mode.entry front (r.bit.getD false)) (jump next))
      (jump .beginMask))

/-- Each field consumes one mask entry. The current wire index is a unary
counter that is restored and advanced after a wire occurrence. -/
def instructions : Label → Code
  | .begin => emit [true, false, false] (jump .arity)
  | .arity =>
    .pop .mask (fun r x => { r with mask := x })
      (.branch (fun r => r.mask.isSome)
        (.push .savedMask (fun r => r.mask.getD none) (emit [true] (jump .arity)))
        (emit [false] (jump .restoreMask)))
  | .restoreMask =>
    .pop .savedMask (fun r x => { r with mask := x })
      (.branch (fun r => r.mask.isSome) (.push .mask (fun r => r.mask.getD none) (jump .restoreMask)) (jump .field))
  | .field =>
    .pop .mask (fun r x => { r with mask := x })
      (.branch (fun r => r.mask.isSome)
        (.branch (fun r => (r.mask.getD none).isSome)
          (.branch (fun r => (r.mask.getD none).getD false)
            (emit [false, true, false] (jump .wire))
            (emit [false, true, true, false, true, false] (jump .wire)))
          (emit [false, false, true] indexNext))
        (jump .finish))
  | .wire =>
    .pop .index (fun r x => { r with present := x.isSome })
      (.branch (fun r => r.present)
        (.push .savedIndex (fun _ => ()) (emit [true] (jump .wire)))
        (emit [false] (jump .restoreWire)))
  | .restoreWire =>
    .pop .savedIndex (fun r x => { r with present := x.isSome })
      (.branch (fun r => r.present) (.push .index (fun _ => ()) (jump .restoreWire)) indexNext)
  | .finish =>
    .pop .reversed (fun r x => { r with bit := x })
      (.branch (fun r => r.bit.isSome) (.push .output (fun r => r.bit.getD false) (jump .finish))
        (.load (fun _ => clear) .halt))
  | .collectFront mode =>
    .pop .cut (fun r x => { r with present := x.isSome })
      (.branch (fun r => r.present) (collect mode true (.collectFront mode)) (jump (.collectBack mode)))
  | .collectBack mode => collect mode false (.collectBack mode)
  | .beginMask =>
    .pop .savedMask (fun r x => { r with mask := x })
      (.branch (fun r => r.mask.isSome) (.push .mask (fun r => r.mask.getD none) (jump .beginMask)) (jump .begin))

def machine : FinTM2 where
  K := Stack
  k₀ := .mask
  k₁ := .output
  Γ := Alphabet
  Λ := Label
  main := .begin
  σ := Register
  initialState := clear
  Γk₀Fin := inferInstanceAs (Fintype Mask)
  m := instructions

structure Tapes where
  mask : List Mask := []
  savedMask : List Mask := []
  index : List Unit := []
  savedIndex : List Unit := []
  reversed : List Bool := []
  output : List Bool := []
  bound : List Bool := []
  cut : List Unit := []

def config (l : Option Label) (r : Register) (s : Tapes) : Cfg :=
  ⟨l, r, fun k => match k with
    | .mask => s.mask | .savedMask => s.savedMask | .index => s.index
    | .savedIndex => s.savedIndex | .reversed => s.reversed | .output => s.output
    | .bound => s.bound | .cut => s.cut⟩

def ready (l : Label) (s : Tapes) : Cfg := config (some l) clear s

def start (wire : Nat) (mask : List Mask) : Cfg :=
  ready .begin { mask, index := List.replicate wire () }

def final (wire : Nat) (mask : List Mask) : Cfg :=
  config none clear { index := List.replicate (wire + mask.length) (), output := formulaBits wire mask }

def timeBound (wire count : Nat) : Nat := 8 * (count + 1) * (wire + count + 6)

def startMasked (mode : MaskMode) (wire cut : Nat) (word : List Bool) : Cfg :=
  ready (.collectFront mode) { bound := word, cut := List.replicate cut (), index := List.replicate wire () }

def maskedTime (wire count : Nat) : Nat := 2 * count + 3 + timeBound wire count

end NPOracle.FormulaWireBlockTM
