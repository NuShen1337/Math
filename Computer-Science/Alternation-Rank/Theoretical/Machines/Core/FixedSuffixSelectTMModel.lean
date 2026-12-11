import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Tactic.DeriveFintype
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace NPOracle.FixedSuffixSelectTM

open Turing

/-- Keep every bit preceding the masked suffix. The mask is indexed from
the last input bit backwards, so the raw prefix need not be parsed. -/
def selectReversed : List Bool → List Bool → List Bool
  | [], bits => bits
  | _ :: _, [] => []
  | keep :: rest, bit :: bits =>
    if keep then bit :: selectReversed rest bits else selectReversed rest bits

def selectSuffix (mask bits : List Bool) : List Bool := (selectReversed mask bits.reverse).reverse

inductive Stack where
  | input | reversed | output
  deriving DecidableEq

instance : Fintype Stack := Fintype.ofList [.input, .reversed, .output] (by intro k; cases k <;> simp)

inductive Label (width : Nat) where
  | reverse | select (i : Fin (width + 1)) | restore
  deriving Fintype

abbrev Alphabet := fun _ : Stack => Bool
abbrev Code (width : Nat) := TM2.Stmt Alphabet (Label width) (Option Bool)
abbrev Cfg (width : Nat) := TM2.Cfg Alphabet (Label width) (Option Bool)

def jump {width : Nat} (label : Label width) : Code width := .load (fun _ => none) (.goto fun _ => label)
def readBit {width : Nat} (tape : Stack) (after : Code width) : Code width := .pop tape (fun _ bit => bit) after
def writeBit {width : Nat} (tape : Stack) (after : Code width) : Code width := .push tape (Option.getD · false) after

def instructions (mask : List Bool) : Label mask.length → Code mask.length
  | .reverse => readBit .input (.branch Option.isSome (writeBit .reversed (jump .reverse)) (jump (.select 0)))
  | .select i =>
    if h : i.val < mask.length then
      let next := jump (.select ⟨i.val + 1, by omega⟩)
      readBit .reversed (.branch Option.isSome (if mask[i.val] then writeBit .output next else next)
        (.load (fun _ => none) .halt))
    else jump .restore
  | .restore => readBit .reversed (.branch Option.isSome (writeBit .output (jump .restore))
      (.load (fun _ => none) .halt))

def machine (mask : List Bool) : FinTM2 where
  K := Stack
  Γ := Alphabet
  k₀ := .input
  k₁ := .output
  Λ := Label mask.length
  main := .reverse
  σ := Option Bool
  initialState := none
  m := instructions mask

def config {width : Nat} (label : Option (Label width)) (input reversed output : List Bool) : Cfg width :=
  ⟨label, none, fun | .input => input | .reversed => reversed | .output => output⟩

noncomputable def suffixClock : Polynomial Nat := 2 * Polynomial.X + 3

end NPOracle.FixedSuffixSelectTM
