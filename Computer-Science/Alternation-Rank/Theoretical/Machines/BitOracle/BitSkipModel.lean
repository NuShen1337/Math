import Theoretical.Machines.BitOracle.BitEmitModel

namespace NPOracle.BitSkip

open Turing Polynomial

/-- Read a unary index and remove that many bits from the remaining word.
A missing separator or an index beyond the payload gives the empty word. -/
def skip : List Bool → List Bool
  | [] => []
  | false :: xs => xs
  | true :: xs => (skip xs).tail

abbrev Cfg := TM2.Cfg (fun _ : Bool => Bool) Bool (Option Bool)
abbrev Code := TM2.Stmt (fun _ : Bool => Bool) Bool (Option Bool)

def clear (s : Code) : Code := .load (fun _ => none) s

def instructions : Bool → Code
  | false => .pop false (fun _ x => x) (.branch (fun x => x.getD false)
      (.push true (fun _ => true) (clear (.goto fun _ => false)))
      (clear (.goto fun _ => true)))
  | true => .pop true (fun _ x => x) (.branch Option.isSome
      (.pop false (fun _ _ => none) (.goto fun _ => true)) (clear .halt))

def machine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := false
  Γ := fun _ => Bool
  Λ := Bool
  main := false
  σ := Option Bool
  initialState := none
  m := instructions

noncomputable def clock : Polynomial Nat := 2 * X + 2

end NPOracle.BitSkip
