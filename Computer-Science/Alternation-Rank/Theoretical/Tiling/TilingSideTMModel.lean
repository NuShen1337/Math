import Theoretical.Machines.Core.BinaryWordModel
import Theoretical.Machines.Core.ThresholdEncodingModel
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Tactic.DeriveFintype

namespace NPOracle.GridTiling.TilingSideTM

open Turing

inductive Stack where
  | raw | side | width | predecessorInput | predecessor
  | factor | multiplier | accumulator | savedFactor | reversedSum | threshold
  deriving DecidableEq

instance : Fintype Stack := Fintype.ofList
  [.raw, .side, .width, .predecessorInput, .predecessor, .factor, .multiplier,
    .accumulator, .savedFactor, .reversedSum, .threshold]
  (by intro k; cases k <;> simp)

inductive Label where
  | stripSide | copySide | digit | add | restoreFactor | reverseSum
  | reverseThreshold | trimThreshold | borrow | copyPredecessor
  deriving DecidableEq

instance : Fintype Label := Fintype.ofList
  [.stripSide, .copySide, .digit, .add, .restoreFactor, .reverseSum,
    .reverseThreshold, .trimThreshold, .borrow, .copyPredecessor]
  (by intro l; cases l <;> simp)

abbrev Alphabet (_ : Stack) := Bool

structure Register where
  bit : Option Bool := none
  other : Option Bool := none
  carry : Bool := false
  deriving Fintype

def clear : Register := {}

abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Code := TM2.Stmt Alphabet Label Register

def jump (l : Label) : Code := .load (fun _ => clear) (.goto fun _ => l)

def readBit (k : Stack) (next : Code) : Code := .pop k (fun r b => { r with bit := b }) next

def writeSideDigit : Code :=
  .push .side (fun r => r.bit.getD false) (.push .predecessorInput (fun r => r.bit.getD false)
    (.push .factor (fun r => r.bit.getD false) (.push .multiplier (fun r => r.bit.getD false)
      (.push .width (fun _ => true) (jump .copySide)))))

def writeSumDigit : Code :=
  .push .reversedSum (fun r => BinaryWord.sumBit (r.bit.getD false) (r.other.getD false) r.carry)
    (.load (fun r => { clear with carry := BinaryWord.carryBit (r.bit.getD false) (r.other.getD false) r.carry })
      (.goto fun _ => .add))

/-- The multiplier consumes one bit at a time. A set bit triggers a
ripple-carry addition that restores the multiplicand before shifting it. -/
def instructions : Label → Code
  | .stripSide =>
    readBit .raw (.branch (fun r => r.bit == some false) (jump .stripSide)
      (.branch (fun r => r.bit.isSome) writeSideDigit (jump .digit)))
  | .copySide => readBit .raw (.branch (fun r => r.bit.isSome) writeSideDigit (jump .digit))
  | .digit =>
    readBit .multiplier (.branch (fun r => r.bit == some true) (jump .add)
      (.branch (fun r => r.bit.isSome) (.push .factor (fun _ => false) (jump .digit))
        (.push .accumulator (fun _ => false) (jump .reverseThreshold))))
  | .add =>
    readBit .factor (.pop .accumulator (fun r b => { r with other := b })
      (.branch (fun r => r.bit.isSome) (.push .savedFactor (fun r => r.bit.getD false) writeSumDigit)
        (.branch (fun r => r.other.isSome) writeSumDigit
          (.branch (fun r => r.carry) (.push .reversedSum (fun _ => true) (jump .restoreFactor))
            (jump .restoreFactor)))))
  | .restoreFactor =>
    readBit .savedFactor (.branch (fun r => r.bit.isSome)
      (.push .factor (fun r => r.bit.getD false) (jump .restoreFactor))
      (.push .factor (fun _ => false) (jump .reverseSum)))
  | .reverseSum =>
    readBit .reversedSum (.branch (fun r => r.bit.isSome)
      (.push .accumulator (fun r => r.bit.getD false) (jump .reverseSum))
      (jump .digit))
  | .reverseThreshold =>
    readBit .accumulator (.branch (fun r => r.bit.isSome)
      (.push .threshold (fun r => r.bit.getD false) (jump .reverseThreshold))
      (jump .trimThreshold))
  | .trimThreshold =>
    .peek .threshold (fun r b => { r with bit := b })
      (.branch (fun r => r.bit == some false) (.pop .threshold (fun r _ => r) (jump .trimThreshold))
        (jump .borrow))
  | .borrow =>
    readBit .predecessorInput (.branch (fun r => r.bit == some false)
      (.push .predecessor (fun _ => true) (jump .borrow))
      (.branch (fun r => r.bit.isSome) (.push .predecessor (fun _ => false) (jump .copyPredecessor)) .halt))
  | .copyPredecessor =>
    readBit .predecessorInput (.branch (fun r => r.bit.isSome)
      (.push .predecessor (fun r => r.bit.getD false) (jump .copyPredecessor)) .halt)

def machine : FinTM2 where
  K := Stack
  k₀ := .raw
  k₁ := .threshold
  Γ := Alphabet
  Λ := Label
  main := .stripSide
  σ := Register
  initialState := clear
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

structure Tapes where
  raw : List Bool := []
  side : List Bool := []
  width : List Bool := []
  predecessorInput : List Bool := []
  predecessor : List Bool := []
  factor : List Bool := []
  multiplier : List Bool := []
  accumulator : List Bool := []
  savedFactor : List Bool := []
  reversedSum : List Bool := []
  threshold : List Bool := []

def config (l : Option Label) (r : Register) (s : Tapes) : Cfg :=
  ⟨l, r, fun k => match k with
    | .raw => s.raw | .side => s.side | .width => s.width
    | .predecessorInput => s.predecessorInput | .predecessor => s.predecessor
    | .factor => s.factor | .multiplier => s.multiplier | .accumulator => s.accumulator
    | .savedFactor => s.savedFactor | .reversedSum => s.reversedSum | .threshold => s.threshold⟩

def ready (l : Label) (s : Tapes) : Cfg := config (some l) clear s

def predecessorWord (bits : List Bool) : List Bool :=
  ((BinaryWord.decrement (ThresholdEncoding.encodeNat (ThresholdEncoding.readNat bits)).reverse).getD []).reverse

def final (bits : List Bool) : Cfg :=
  let n := ThresholdEncoding.readNat bits
  let side := (ThresholdEncoding.encodeNat n).reverse
  config none clear {
    side, width := List.replicate n.size true,
    predecessor := predecessorWord bits, factor := List.replicate n.size false ++ side,
    threshold := ThresholdEncoding.encodeNat (2 * (n * n)) }

def timeBound (L : Nat) : Nat := 24 * (L + 1) ^ 2

end NPOracle.GridTiling.TilingSideTM
