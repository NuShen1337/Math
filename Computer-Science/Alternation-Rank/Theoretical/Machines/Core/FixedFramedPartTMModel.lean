import Theoretical.Machines.SAT.RawSATBatchModel
import Mathlib.Tactic.DeriveFintype

namespace NPOracle.FixedFramedPartTM

open Turing

inductive Stack where
  | input | length | reversed | output
  deriving DecidableEq

instance : Fintype Stack :=
  Fintype.ofList [.input, .length, .reversed, .output] (by intro k; cases k <;> simp)

inductive Label (width : Nat) where
  | header | body | suffix (remaining : Fin (width + 1)) | tail | restore
  deriving Fintype

abbrev Alphabet := fun _ : Stack => Bool
abbrev Code (width : Nat) := TM2.Stmt Alphabet (Label width) (Option Bool)
abbrev Cfg (width : Nat) := TM2.Cfg Alphabet (Label width) (Option Bool)

def jump {w : Nat} (l : Label w) : Code w := .load (fun _ => none) (.goto fun _ => l)
def reject {w : Nat} : Code w := .load (fun _ => none) .halt
def pop {w : Nat} (s : Stack) (next : Code w) : Code w := .pop s (fun _ b => b) next
def push {w : Nat} (s : Stack) (next : Code w) : Code w := .push s (Option.getD · false) next
def keep {w : Nat} (front : Bool) (next : Code w) : Code w :=
  if front then push .reversed next else next

def instructions (front : Bool) (w : Nat) : Label w → Code w
  | .header => pop .input (.branch (· == some true) (.push .length (fun _ => true) (keep front (jump .header)))
      (.branch Option.isSome (keep front (jump .body)) reject))
  | .body => pop .length (.branch Option.isSome (pop .input (.branch Option.isSome (keep front (jump .body)) reject))
      (jump (.suffix ⟨w, by omega⟩)))
  | .suffix n =>
    if h : 0 < n.val then
      pop .input (.branch Option.isSome (keep front (jump (.suffix ⟨n.val - 1, by have := n.isLt; omega⟩))) reject)
    else jump (if front then .restore else .tail)
  | .tail => pop .input (.branch Option.isSome (push .reversed (jump .tail)) (jump .restore))
  | .restore => pop .reversed (.branch Option.isSome (push .output (jump .restore)) reject)

/-- Select either the delimited word followed by a fixed-width tape, or
the bits that follow that tape. The word itself may have any length. -/
def machine (front : Bool) (w : Nat) : FinTM2 where
  K := Stack
  Γ := Alphabet
  k₀ := .input
  k₁ := .output
  Λ := Label w
  main := .header
  σ := Option Bool
  initialState := none
  m := instructions front w

structure Tapes where
  input : List Bool := []
  length : List Bool := []
  reversed : List Bool := []
  output : List Bool := []

def config {w : Nat} (l : Option (Label w)) (t : Tapes) : Cfg w :=
  ⟨l, none, fun | .input => t.input | .length => t.length | .reversed => t.reversed | .output => t.output⟩

def saved (front : Bool) (bits : List Bool) : List Bool := if front then bits else []

end NPOracle.FixedFramedPartTM
