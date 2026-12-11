import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Tactic.DeriveFintype

namespace NPOracle.QueryTemplateTM

open Turing

inductive Piece where
  | fixed (bit : Bool)
  | nextBit
  deriving DecidableEq, Fintype

inductive Stack where
  | template | bits | reversed | output
  deriving DecidableEq

instance : Fintype Stack := Fintype.ofList [.template, .bits, .reversed, .output] (by intro k; cases k <;> simp)

inductive Label where
  | read | finish
  deriving DecidableEq

instance : Fintype Label := Fintype.ofList [.read, .finish] (by intro k; cases k <;> simp)

structure Register where
  piece : Option Piece := none
  bit : Option Bool := none
  valid : Bool := false
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .template => Piece
  | _ => Bool

abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Cfg := TM2.Cfg Alphabet Label Register

def jump (l : Label) : Code := .load (fun _ => {}) (.goto fun _ => l)

def fixedValue (r : Register) : Option Bool :=
  match r.piece with
  | some (.fixed b) => some b
  | _ => none

def stop (valid : Bool) : Code := .load (fun _ => { valid }) .halt

def instructions : Label → Code
  | .read => .pop .template (fun r p => { r with piece := p })
      (.branch (fun r => r.piece.isSome)
        (.branch (fun r => (fixedValue r).isSome)
          (.push .reversed (fun r => (fixedValue r).getD false) (jump .read))
          (.pop .bits (fun r b => { r with bit := b })
            (.branch (fun r => r.bit.isSome)
              (.push .reversed (fun r => r.bit.getD false) (jump .read)) (stop false))))
        (.peek .bits (fun r b => { r with bit := b })
          (.branch (fun r => r.bit.isSome) (stop false) (jump .finish))))
  | .finish => .pop .reversed (fun r b => { r with bit := b })
      (.branch (fun r => r.bit.isSome) (.push .output (fun r => r.bit.getD false) (jump .finish)) (stop true))

def machine : FinTM2 where
  K := Stack
  Γ := Alphabet
  Λ := Label
  σ := Register
  main := .read
  initialState := {}
  k₀ := .template
  k₁ := .output
  Γk₀Fin := inferInstanceAs (Fintype Piece)
  m := instructions

def config (label : Option Label) (ok : Bool) (pattern : List Piece) (bits reversed output : List Bool) : Cfg :=
  ⟨label, { valid := ok }, fun k => match k with
    | .template => pattern | .bits => bits | .reversed => reversed | .output => output⟩

def start (pattern : List Piece) (bits : List Bool) : Cfg := config (some .read) false pattern bits [] []

def final (word : List Bool) : Cfg := config none true [] [] [] word

/-- Fill each occurrence of `nextBit` using exactly one supplied bit.
Missing and extra bits both invalidate the request. -/
def fill : List Piece → List Bool → Option (List Bool)
  | [], [] => some []
  | [], _ :: _ => none
  | .fixed b :: tail, bits => (fill tail bits).map (b :: ·)
  | .nextBit :: _, [] => none
  | .nextBit :: tail, b :: bits => (fill tail bits).map (b :: ·)

end NPOracle.QueryTemplateTM
