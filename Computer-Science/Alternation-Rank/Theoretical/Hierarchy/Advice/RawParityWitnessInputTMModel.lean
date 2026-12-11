import Theoretical.Machines.Circuits.RawCircuitTMModel

namespace NPOracle.RawParityWitnessInputTM

open Turing

inductive Stack where
  | word | witness | reversed | count
  deriving DecidableEq

instance : Fintype Stack := Fintype.ofList [.word, .witness, .reversed, .count] (by intro k; cases k <;> simp)

inductive Label where
  | arity | prefix | body | restore
  deriving DecidableEq

instance : Fintype Label := Fintype.ofList [.arity, .prefix, .body, .restore] (by intro l; cases l <;> simp)

def Alphabet : Stack → Type
  | .count => Unit
  | _ => Bool

structure Register where
  bit : Option Bool := none
  present : Bool := false
  valid : Bool := false
  deriving DecidableEq, Fintype

abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Cfg := TM2.Cfg Alphabet Label Register

def jump (label : Label) : Code := .load (fun _ => {}) (.goto fun _ => label)

def leave (valid : Bool) : Code := .load (fun _ => {valid}) .halt

def instructions : Label → Code
  | .arity =>
    .pop .word (fun r bit => {r with bit})
      (.branch (fun r => r.bit == some true)
        (.push .count (fun _ => ()) (.push .reversed (fun _ => true) (jump .arity)))
        (.branch (fun r => r.bit == some false) (.push .reversed (fun _ => false) (jump .prefix)) (leave false)))
  | .prefix =>
    .pop .count (fun r value => {r with present := value.isSome})
      (.branch (·.present)
        (.pop .witness (fun r bit => {r with bit})
          (.branch (fun r => r.bit.isSome) (.push .reversed (fun r => r.bit.getD false) (jump .prefix)) (leave false)))
        (jump .body))
  | .body =>
    .pop .word (fun r bit => {r with bit})
      (.branch (fun r => r.bit.isSome) (.push .reversed (fun r => r.bit.getD false) (jump .body)) (jump .restore))
  | .restore =>
    .pop .reversed (fun r bit => {r with bit})
      (.branch (fun r => r.bit.isSome) (.push .word (fun r => r.bit.getD false) (jump .restore)) (leave true))

def machine : FinTM2 where
  K := Stack
  Γ := Alphabet
  Λ := Label
  σ := Register
  k₀ := .word
  k₁ := .word
  main := .arity
  initialState := {}
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

def config (label : Option Label) (valid : Bool) (word witness reverse : List Bool) (count : Nat) : Cfg :=
  ⟨label, {valid}, fun k => match k with
    | .word => word
    | .witness => witness
    | .reversed => reverse
    | .count => List.replicate count ()⟩

def start (word witness : List Bool) : Cfg := config (some .arity) false word witness [] 0

def final (input tail : List Bool) : Cfg := config none true input tail [] 0

end NPOracle.RawParityWitnessInputTM
