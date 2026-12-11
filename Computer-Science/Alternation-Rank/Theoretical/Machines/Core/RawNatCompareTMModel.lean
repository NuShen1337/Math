import Theoretical.Machines.Core.BinaryWordModel
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Tactic.DeriveFintype

namespace NPOracle.RawNatCompareTM

open Turing

inductive Stack where
  | input (right : Bool)
  | digit (right : Bool)
  deriving DecidableEq, Fintype

abbrev Alphabet (_ : Stack) := Bool

inductive Label where
  | reverse (right : Bool)
  | compare
  deriving DecidableEq, Fintype

structure Register where
  left : Option Bool := none
  right : Option Bool := none
  le : Bool := true
  deriving Fintype

abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Cfg := TM2.Cfg Alphabet Label Register

def extend (prior x y : Bool) : Bool := if x = y then prior else y

def jump (label : Label) : Code := .load (fun r => {le := r.le}) (.goto fun _ => label)

def instructions : Label → Code
  | .reverse r => .pop (.input r) (fun t b => {t with left := b})
      (.branch (·.left.isSome) (.push (.digit r) (fun t => t.left.getD false) (jump (.reverse r)))
        (jump (if r then .compare else .reverse true)))
  | .compare => .pop (.digit false) (fun t b => {t with left := b})
      (.pop (.digit true) (fun t b => {t with right := b})
        (.branch (fun t => t.left.isSome || t.right.isSome)
          (.load (fun t => {le := extend t.le (t.left.getD false) (t.right.getD false)}) (.goto fun _ => .compare))
          (.load (fun t => {le := t.le}) .halt)))

def machine : FinTM2 where
  K := Stack
  k₀ := .input false
  k₁ := .input false
  Γ := Alphabet
  Λ := Label
  main := .reverse false
  σ := Register
  initialState := {}
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

structure Tapes where
  left : List Bool := []
  right : List Bool := []
  lowLeft : List Bool := []
  lowRight : List Bool := []

def config (l : Option Label) (le : Bool) (t : Tapes) : Cfg :=
  ⟨l,{le},fun | .input false => t.left | .input true => t.right | .digit false => t.lowLeft | .digit true => t.lowRight⟩

def start (left right : List Bool) : Cfg := config (some (.reverse false)) true {left,right}

def final (b : Bool) : Cfg := config none b {}

def timeBound (left right : Nat) := 2*(left+right)+3

end NPOracle.RawNatCompareTM
