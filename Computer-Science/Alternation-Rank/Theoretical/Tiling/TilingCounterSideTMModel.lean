import Theoretical.Tiling.TilingCounterSideWordModel
import Mathlib.Computability.TuringMachine.Computable

namespace NPOracle.GridTiling.TapeMachine.BinaryClock.SideTM

open Turing

inductive Stack
  | source | staging | marks | digits | borrowed | output
  deriving DecidableEq

instance : Fintype Stack := Fintype.ofList [.source, .staging, .marks, .digits, .borrowed, .output]
  (by intro k; cases k <;> simp)

inductive Label
  | seed | copy | place | next | borrow | restore | finish
  deriving DecidableEq

instance : Fintype Label := Fintype.ofList [.seed, .copy, .place, .next, .borrow, .restore, .finish]
  (by intro k; cases k <;> simp)

abbrev Alphabet (_ : Stack) := Bool
abbrev Code := TM2.Stmt Alphabet Label (Option Bool)
abbrev Cfg := TM2.Cfg Alphabet Label (Option Bool)

def jump (label : Label) : Code := .load (fun _ => none) (.goto fun _ => label)
def halt : Code := .load (fun _ => none) .halt
def read (slot : Stack) (next : Code) : Code := .pop slot (fun _ b => b) next
def pushBit (slot : Stack) (next : Code) : Code := .push slot (Option.getD · false) next

/-- Preserve one cursor over the bits of the payload. For each one, a
borrow changes the low accumulator digits and restores the traversed
prefix. The final pass serializes the side in the source format. -/
def instructions : Label → Code
  | .seed => .push .digits (fun _ => true) (.push .output (fun _ => false) (jump .copy))
  | .copy => read .source (.branch Option.isSome
      (pushBit .staging (pushBit .marks (jump .copy))) (jump .place))
  | .place => read .staging (.branch Option.isSome
      (pushBit .digits (jump .place)) (.push .digits (fun _ => true) (jump .next)))
  | .next => read .marks (.branch (· == some true) (jump .borrow)
      (.branch Option.isSome (jump .next) (jump .finish)))
  | .borrow => read .digits (.branch (· == some true) (.push .digits (fun _ => false) (jump .restore))
      (.branch Option.isSome (.push .borrowed (fun _ => true) (jump .borrow)) halt))
  | .restore => read .borrowed (.branch Option.isSome (.push .digits (fun _ => true) (jump .restore)) (jump .next))
  | .finish => read .digits (.branch Option.isSome (pushBit .output (jump .finish)) halt)

abbrev machine : FinTM2 where
  K := Stack
  Γ := Alphabet
  Λ := Label
  σ := Option Bool
  k₀ := .source
  k₁ := .output
  main := .seed
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

structure Tapes where
  source : List Bool := []
  staging : List Bool := []
  marks : List Bool := []
  digits : List Bool := []
  borrowed : List Bool := []
  output : List Bool := []

def configure (label : Option Label) (t : Tapes) : Cfg := ⟨label, none, fun
  | .source => t.source
  | .staging => t.staging
  | .marks => t.marks
  | .digits => t.digits
  | .borrowed => t.borrowed
  | .output => t.output⟩

def ready (label : Label) (t : Tapes) : Cfg := configure (some label) t

def timeBound (length : Nat) : Nat := 16 * (length + 1)^2

end NPOracle.GridTiling.TapeMachine.BinaryClock.SideTM
