import Theoretical.Machines.BitOracle.BitQuerySubstitutionModel
import Mathlib.Tactic.DeriveFintype

namespace NPOracle.GeneratedBitQuery

open Turing SATQueryCertificate Polynomial

inductive Control (L : Type) where
  | work (l : L)
  | ask
  | erase (answer : Bool)
  deriving Fintype

variable (G : Generator)

abbrev Label := Control G.machine.Λ
abbrev Reg := G.machine.σ ⊕ Bool
abbrev Code := TM2.Stmt G.machine.Γ (Label G) (Reg G)
abbrev Cfg := TM2.Cfg G.machine.Γ (Label G) (Reg G)

def phase : StackPhaseLink.Phase G.machine.Γ G.machine.Λ G.machine.σ G.machine.Γ (Label G) (Reg G) where
  slot := id
  alphabet _ := rfl
  load := Sum.elim id (fun _ => G.machine.initialState)
  save := .inl
  label := .work
  stop := .ask

def instructions : Label G → Code G
  | .work l => StackPhaseLink.code (phase G) (G.machine.m l)
  | .ask => .halt
  | .erase b => .pop G.machine.k₁ (fun _ x => .inr x.isSome)
      (.branch (Sum.elim (fun _ => false) id)
        (.load (fun _ => .inl G.machine.initialState) (.goto fun _ => .erase b))
        (.push G.machine.k₁ (fun _ => (Equiv.cast G.outputBool).symm b)
          (.load (fun _ => .inl G.machine.initialState) .halt)))

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin in
abbrev machine : BitOracleTime.Machine where
  base := {
    K := G.machine.K
    k₀ := G.machine.k₀
    k₁ := G.machine.k₁
    Γ := G.machine.Γ
    Γk₀Fin := G.machine.Γk₀Fin
    Λ := Label G
    main := .work G.machine.main
    σ := Reg G
    initialState := .inl G.machine.initialState
    m := instructions G }
  inputAlphabet := Equiv.cast G.inputBool
  outputAlphabet := Equiv.cast G.outputBool
  queryStack := G.machine.k₁
  queryAlphabet := Equiv.cast G.outputBool
  calls l := match l with | .ask => true | _ => false
  resume _ b := .goto fun _ => .erase b

noncomputable def time : Polynomial Nat := G.clock + G.queryClock + C 2

end NPOracle.GeneratedBitQuery
