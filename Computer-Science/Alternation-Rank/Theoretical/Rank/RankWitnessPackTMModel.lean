import Theoretical.Rank.RankVerifierTMModel

namespace NPOracle.RankWitnessPackTM

open Turing

inductive Stack where
  | instanceBits | reversed | length | output
  deriving DecidableEq

instance : Fintype Stack := Fintype.ofList [.instanceBits,.reversed,.length,.output] (by intro k; cases k <;> simp)

abbrev Alphabet : Stack → Type
  | .length => Unit
  | _ => Bool

inductive Label where
  | scan | restore | length
  deriving DecidableEq

instance : Fintype Label := Fintype.ofList [.scan,.restore,.length] (by intro l; cases l <;> simp)

abbrev Register := Option Bool
abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Code := TM2.Stmt Alphabet Label Register

def jump (l : Label) : Code := .load (fun _ => none) (.goto fun _ => l)

def instructions : Label → Code
  | .scan => .pop .instanceBits (fun _ b => b)
      (.branch Option.isSome
        (.push .reversed (fun b => b.getD false) (.push .length (fun _ => ()) (jump .scan))) (jump .restore))
  | .restore => .pop .reversed (fun _ b => b)
      (.branch Option.isSome (.push .output (fun b => b.getD false) (jump .restore))
        (.push .output (fun _ => false) (jump .length)))
  | .length => .pop .length (fun _ u => some u.isSome)
      (.branch (fun b => b.getD false) (.push .output (fun _ => true) (jump .length)) (.load (fun _ => none) .halt))

def machine : FinTM2 where
  K := Stack
  k₀ := .instanceBits
  k₁ := .output
  Γ := Alphabet
  Λ := Label
  main := .scan
  σ := Register
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

def config (l : Option Label) (bits reverse output : List Bool) (length : List Unit) : Cfg :=
  ⟨l,none,fun | .instanceBits => bits | .reversed => reverse | .output => output | .length => length⟩

def start (bits witness : List Bool) : Cfg := config (some .scan) bits [] witness []

def timeBound (n : Nat) := 3*n+3

end NPOracle.RankWitnessPackTM
