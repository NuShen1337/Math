import Mathlib.Computability.TuringMachine.Computable

namespace NPOracle.AdaptiveTapeXorTM

open Turing StateTransition

inductive Stack where
  | tape | translate | reversed | output
  deriving DecidableEq

instance : Fintype Stack := Fintype.ofList [.tape, .translate, .reversed, .output] (by intro k; cases k <;> simp)

inductive Label where
  | xorBits | restore
  deriving DecidableEq

instance : Fintype Label := Fintype.ofList [.xorBits, .restore] (by intro l; cases l <;> simp)

structure Register where
  left : Option Bool := none
  right : Option Bool := none
  deriving Fintype

abbrev Cfg := TM2.Cfg (fun _ : Stack => Bool) Label Register
abbrev Code := TM2.Stmt (fun _ : Stack => Bool) Label Register

def jump (l : Label) : Code := .load (fun _ => {}) (.goto fun _ => l)

def instructions : Label → Code
  | .xorBits => .pop .tape (fun _ b => { left := b })
      (.pop .translate (fun r b => { r with right := b })
        (.branch (fun r => r.left.isSome && r.right.isSome)
          (.push .reversed (fun r => xor (r.left.getD false) (r.right.getD false)) (jump .xorBits)) (jump .restore)))
  | .restore => .pop .reversed (fun _ b => { left := b })
      (.branch (fun r => r.left.isSome) (.push .output (fun r => r.left.getD false) (jump .restore))
        (.load (fun _ => {}) .halt))

def machine : FinTM2 where
  K := Stack
  Γ := fun _ => Bool
  Λ := Label
  σ := Register
  k₀ := .tape
  k₁ := .output
  main := .xorBits
  initialState := {}
  Γk₀Fin := inferInstance
  m := instructions

def config (l : Option Label) (tape translate reversed output : List Bool) : Cfg :=
  ⟨l, {}, fun | .tape => tape | .translate => translate | .reversed => reversed | .output => output⟩

abbrev RunsIn (a b : Cfg) (n : Nat) := Nonempty (EvalsToInTime machine.step a (some b) n)

end NPOracle.AdaptiveTapeXorTM
