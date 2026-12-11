import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Tactic.DeriveFintype

namespace NPOracle.FixedWidthCounterTM

open Turing

inductive Stack where
  | digits | carry
  deriving DecidableEq

instance : Fintype Stack := Fintype.ofList [.digits,.carry] (by intro k; cases k <;> simp)

abbrev Alphabet : Stack → Type
  | .digits => Bool
  | .carry => Unit

inductive Label where
  | increment | restore
  deriving DecidableEq

instance : Fintype Label := Fintype.ofList [.increment,.restore] (by intro l; cases l <;> simp)

abbrev Cfg := TM2.Cfg Alphabet Label (Option Bool)
abbrev Code := TM2.Stmt Alphabet Label (Option Bool)

def jump (l : Label) : Code := .load (fun _ => none) (.goto fun _ => l)

/-- Advance the little-endian word. Reaching the end of the digit tape
while carrying signals overflow. Otherwise restore the changed low bits
from the carry tape. -/
def instructions : Label → Code
  | .increment => .pop .digits (fun _ b => b)
      (.branch (· == some true) (.push .carry (fun _ => ()) (jump .increment))
        (.branch (· == some false) (.push .digits (fun _ => true) (jump .restore))
          (.load (fun _ => none) .halt)))
  | .restore => .pop .carry (fun _ u => some u.isSome)
      (.branch (· == some true) (.push .digits (fun _ => false) (jump .restore))
        (.load (fun _ => some true) .halt))

def machine : FinTM2 where
  K := Stack
  k₀ := .digits
  k₁ := .digits
  Γ := Alphabet
  Λ := Label
  main := .increment
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

def config (l : Option Label) (r : Option Bool) (bits : List Bool) (carry : List Unit) : Cfg :=
  ⟨l,r,fun | .digits => bits | .carry => carry⟩

def start (bits : List Bool) : Cfg := config (some .increment) none bits []

def next : List Bool → Option (List Bool)
  | [] => none
  | false :: bits => some (true :: bits)
  | true :: bits => (next bits).map (false :: ·)

def value : List Bool → Nat
  | [] => 0
  | bit :: bits => bit.toNat + 2 * value bits

def final (bits : List Bool) (carry : List Unit) : Cfg :=
  match next bits with
  | none => config none none [] (List.replicate bits.length () ++ carry)
  | some result => config none (some true) (List.replicate carry.length false ++ result) []

end NPOracle.FixedWidthCounterTM
