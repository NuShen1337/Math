import Theoretical.Machines.Core.ThresholdEncodingModel
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Tactic.DeriveFintype

namespace NPOracle.RankWitnessLengthTM

open Turing

inductive Stack where
  | threshold | width | widthScratch | counter | borrowScratch | witness | scanned
  deriving DecidableEq

instance : Fintype Stack := Fintype.ofList
  [.threshold, .width, .widthScratch, .counter, .borrowScratch, .witness, .scanned]
  (by intro k; cases k <;> simp)

inductive Label where
  | stripZeros | readThreshold | restoreWidth (afterRow : Bool)
  | row | borrow | restoreBorrow | finish | restoreWitness
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .threshold | .counter | .witness | .scanned => Bool
  | _ => Unit

structure Register where
  bit : Option Bool := none
  marked : Bool := false
  accepted : Bool := false
  deriving Fintype

def clear : Register := {}

abbrev Code := TM2.Stmt Alphabet Label Register

def jump (l : Label) : Code := .load (fun _ => clear) (.goto fun _ => l)

def reject : Code := .load (fun _ => clear) .halt

def accept : Code := .load (fun _ => { clear with accepted := true }) .halt

def popUnit (k : Stack) (present absent : Code) : Code :=
  .pop k (fun r u => { r with marked := u.isSome }) (.branch (fun r => r.marked) present absent)

/-- Count the significant threshold bits against the query width.
Each bit that fits is also placed on the little-endian countdown stack. -/
def storeThresholdBit : Code :=
  popUnit .width (.push .widthScratch (fun _ => ())
    (.push .counter (fun r => r.bit.getD false) (jump .readThreshold))) reject

/-- The check consumes one full witness row before each countdown step.
A short row rejects immediately. The original witness is restored on success. -/
def instructions : Label → Code
  | .stripZeros =>
    .pop .threshold (fun r b => { r with bit := b })
      (.branch (fun r => r.bit == some false) (jump .stripZeros)
        (.branch (fun r => r.bit.isSome) storeThresholdBit (jump (.restoreWidth false))))
  | .readThreshold =>
    .pop .threshold (fun r b => { r with bit := b })
      (.branch (fun r => r.bit.isSome) storeThresholdBit (jump (.restoreWidth false)))
  | .restoreWidth afterRow =>
    popUnit .widthScratch (.push .width (fun _ => ()) (jump (.restoreWidth afterRow)))
      (jump (if afterRow then .borrow else .row))
  | .row =>
    popUnit .width
      (.pop .witness (fun r b => { r with bit := b })
        (.branch (fun r => r.bit.isSome)
          (.push .scanned (fun r => r.bit.getD false) (.push .widthScratch (fun _ => ()) (jump .row)))
          reject))
      (jump (.restoreWidth true))
  | .borrow =>
    .pop .counter (fun r b => { r with bit := b })
      (.branch (fun r => r.bit == some true) (.push .counter (fun _ => false) (jump .restoreBorrow))
        (.branch (fun r => r.bit.isSome) (.push .borrowScratch (fun _ => ()) (jump .borrow)) (jump .finish)))
  | .restoreBorrow =>
    popUnit .borrowScratch (.push .counter (fun _ => true) (jump .restoreBorrow)) (jump .row)
  | .finish =>
    .peek .witness (fun r b => { r with bit := b })
      (.branch (fun r => r.bit.isSome) reject (jump .restoreWitness))
  | .restoreWitness =>
    .pop .scanned (fun r b => { r with bit := b })
      (.branch (fun r => r.bit.isSome) (.push .witness (fun r => r.bit.getD false) (jump .restoreWitness)) accept)

def machine : FinTM2 where
  K := Stack
  k₀ := .threshold
  k₁ := .witness
  Γ := Alphabet
  Λ := Label
  main := .stripZeros
  σ := Register
  initialState := clear
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

abbrev Cfg := machine.Cfg

structure Stacks where
  threshold : List Bool := []
  width : List Unit := []
  widthScratch : List Unit := []
  counter : List Bool := []
  borrowScratch : List Unit := []
  witness : List Bool := []
  scanned : List Bool := []

def config (l : Option Label) (r : Register) (s : Stacks) : Cfg :=
  ⟨l, r, fun k => match k with
    | .threshold => s.threshold | .width => s.width | .widthScratch => s.widthScratch
    | .counter => s.counter | .borrowScratch => s.borrowScratch | .witness => s.witness | .scanned => s.scanned⟩

def ready (l : Label) (s : Stacks) : Cfg := config (some l) clear s

def start (n : Nat) (threshold witness : List Bool) : Cfg :=
  ready .stripZeros { threshold := threshold, witness := witness, width := List.replicate n () }

def accepted (c : Cfg) : Bool := (show Register from c.var).accepted

def witnessTape (c : Cfg) : List Bool := c.stk .witness

def fits (n : Nat) (threshold witness : List Bool) : Prop :=
  ThresholdEncoding.readNat threshold < 2 ^ n ∧ witness.length = (ThresholdEncoding.readNat threshold + 1) * n

instance (n : Nat) (threshold witness : List Bool) : Decidable (fits n threshold witness) := by
  unfold fits
  infer_instance

def timeBound (n thresholdLength witnessLength : Nat) : Nat :=
  (2 * thresholdLength + 3) + (4 * n + 6) * (witnessLength + 1) + witnessLength + 2

end NPOracle.RankWitnessLengthTM
