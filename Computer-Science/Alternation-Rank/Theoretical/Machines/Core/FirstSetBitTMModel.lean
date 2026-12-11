import Mathlib.Computability.TuringMachine.Computable

namespace NPOracle.FirstSetBitTM

open Turing

abbrev Stack := Bool
abbrev Alphabet : Stack → Type
  | false => Bool
  | true => Unit

inductive Label where
  | scan | clear
  deriving DecidableEq

instance : Fintype Label := Fintype.ofList [.scan, .clear] (by intro l; cases l <;> simp)

abbrev Cfg := TM2.Cfg Alphabet Label (Option Bool)
abbrev Code := TM2.Stmt Alphabet Label (Option Bool)

def instructions : Label → Code
  | .scan => .pop false (fun _ b => b)
      (.branch (· == some true) .halt
        (.branch (· == some false)
          (.push true (fun _ => ()) (.load (fun _ => none) (.goto fun _ => .scan))) (.goto fun _ => .clear)))
  | .clear => .pop true (fun _ b => if b.isSome then some false else none)
      (.branch (·.isSome) (.load (fun _ => none) (.goto fun _ => .clear)) .halt)

def machine : FinTM2 where
  K := Stack
  Γ := Alphabet
  Λ := Label
  σ := Option Bool
  k₀ := false
  k₁ := true
  main := .scan
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

def config (l : Option Label) (v : Option Bool) (mask : List Bool) (index : Nat) : Cfg :=
  ⟨l, v, fun | false => mask | true => List.replicate index ()⟩

def start (mask : List Bool) : Cfg := config (some .scan) none mask 0

def final (mask : List Bool) : Cfg :=
  match mask.findIdx? id with
  | none => config none none [] 0
  | some j => config none (some true) (mask.drop (j + 1)) j

def timeBound (length : Nat) : Nat := 2 * (length + 1)

end NPOracle.FirstSetBitTM
