import Theoretical.Machines.BitOracle.BitOracleTimeModel

namespace NPOracle.BitValueOracleTime

open Turing StateTransition

/-- A finite machine with a string-valued oracle. One call writes the
entire reply to a designated tape. Reading and processing its bits still
uses the ordinary machine transitions. -/
structure Machine extends FinTM2 where
  inputAlphabet : toFinTM2.Γ toFinTM2.k₀ ≃ Bool
  outputAlphabet : toFinTM2.Γ toFinTM2.k₁ ≃ Bool
  queryStack : toFinTM2.K
  queryAlphabet : toFinTM2.Γ queryStack ≃ Bool
  replyStack : toFinTM2.K
  replyAlphabet : toFinTM2.Γ replyStack ≃ Bool
  calls : toFinTM2.Λ → Bool
  resume : toFinTM2.Λ → TM2.Stmt toFinTM2.Γ toFinTM2.Λ toFinTM2.σ

abbrev Machine.Config (M : Machine) := M.toFinTM2.Cfg

def Machine.step (M : Machine) (oracle : List Bool → List Bool) (c : M.Config) : Option M.Config :=
  letI := M.toFinTM2.kDecidableEq
  match c.l with
  | none => none
  | some label =>
    if M.calls label then
      let query := (c.stk M.queryStack).map M.queryAlphabet
      let reply := (oracle query).map M.replyAlphabet.symm
      some (TM2.stepAux (M.resume label) c.var (Function.update c.stk M.replyStack reply))
    else M.toFinTM2.step c

def ComputesIn (M : Machine) (oracle f : List Bool → List Bool) (time : Polynomial Nat) : Prop :=
  ∀ input, ∃ c : M.Config, Nonempty (EvalsToInTime (M.step oracle)
    (initList M.toFinTM2 (input.map M.inputAlphabet.symm)) (some c) (time.eval input.length)) ∧
    c.l = none ∧ (c.stk M.toFinTM2.k₁).map M.outputAlphabet = f input

def FPWith (oracle f : List Bool → List Bool) : Prop :=
  ∃ (M : Machine) (time : Polynomial Nat), ComputesIn M oracle f time

def FPWithNEXP₂Complete (target : List Bool → List Bool) : Prop :=
  BitOracleTime.FPWithNEXP₂ target ∧ ∀ f, BitOracleTime.FPWithNEXP₂ f → FPWith target f

end NPOracle.BitValueOracleTime
