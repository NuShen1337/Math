import Theoretical.Rank.PolynomialWitnessModel
import Theoretical.Rank.RankWitnessPackTMModel
import Theoretical.Machines.BitOracle.BitMachineComposeModel

namespace NPOracle.WitnessPreprocessingTM

open Turing Polynomial

inductive Work where
  | raw | reversed | width | processed
  deriving DecidableEq

instance : Fintype Work := Fintype.ofList [.raw,.reversed,.width,.processed] (by intro k; cases k <;> simp)

abbrev Slot (A : FinTM2) := Work ⊕ A.K

abbrev Alphabet (A : FinTM2) : Slot A → Type
  | .inl .width => Unit
  | .inl _ => Bool
  | .inr k => A.Γ k

inductive Label (L : Type) where
  | readWidth | take | load
  | reduce (l : L)
  | saveStart | save | write
  | pack (l : RankWitnessPackTM.Label) | finish
  deriving Fintype

abbrev Register (A : FinTM2) := Option Bool ⊕ A.σ
abbrev Code (A : FinTM2) := TM2.Stmt (Alphabet A) (Label A.Λ) (Register A)
abbrev Cfg (A : FinTM2) := TM2.Cfg (Alphabet A) (Label A.Λ) (Register A)

def reducePhase (A : FinTM2) : StackPhaseLink.Phase A.Γ A.Λ A.σ (Alphabet A) (Label A.Λ) (Register A) where
  slot := .inr
  alphabet _ := rfl
  load := Sum.elim (fun _ => A.initialState) id
  save := .inr
  label := .reduce
  stop := .saveStart

def packSlot (A : FinTM2) : RankWitnessPackTM.Stack → Slot A
  | .instanceBits => .inl .processed
  | .reversed => .inl .reversed
  | .length => .inl .width
  | .output => .inl .raw

def packPhase (A : FinTM2) : StackPhaseLink.Phase RankWitnessPackTM.Alphabet RankWitnessPackTM.Label
    RankWitnessPackTM.Register (Alphabet A) (Label A.Λ) (Register A) where
  slot := packSlot A
  alphabet k := by cases k <;> rfl
  load := Sum.elim id (fun _ => none)
  save := .inl
  label := .pack
  stop := .finish

def bit {A : FinTM2} : Register A → Option Bool := Sum.elim id (fun _ => none)

def jump {A : FinTM2} (l : Label A.Λ) : Code A := .load (fun _ => .inl none) (.goto fun _ => l)

def popBit {A : FinTM2} (k : Slot A) (decode : Alphabet A k → Bool) (yes no : Code A) : Code A :=
  .pop k (fun _ b => .inl (b.map decode)) (.branch (fun r => (bit r).isSome) yes no)

def instructions (A : FinTM2) (input : A.Γ A.k₀ ≃ Bool) (output : A.Γ A.k₁ ≃ Bool) : Label A.Λ → Code A
  | .readWidth => popBit (.inl .raw) id
      (.branch (fun r => (bit r).getD false) (.push (.inl .width) (fun _ => ()) (jump .readWidth)) (jump .take))
      (jump .take)
  | .take => .pop (.inl .width) (fun _ t => .inl (some t.isSome))
      (.branch (fun r => (bit r).getD false)
        (popBit (.inl .raw) id (.push (.inl .reversed) (fun r => (bit r).getD false) (jump .take)) (jump .take))
        (jump .load))
  | .load => popBit (.inl .reversed) id
      (.push (.inr A.k₀) (fun r => input.symm ((bit r).getD false)) (jump .load))
      (.load (fun _ => .inr A.initialState) (.goto fun _ => .reduce A.main))
  | .reduce l => StackPhaseLink.code (reducePhase A) (A.m l)
  | .saveStart => jump .save
  | .save => popBit (.inr A.k₁) output
      (.push (.inl .reversed) (fun r => (bit r).getD false) (jump .save)) (jump .write)
  | .write => popBit (.inl .reversed) id
      (.push (.inl .processed) (fun r => (bit r).getD false) (jump .write)) (jump (.pack .scan))
  | .pack l => StackPhaseLink.code (packPhase A) (RankWitnessPackTM.instructions l)
  | .finish => .load (fun _ => .inl none) .halt

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin in
abbrev machine (A : FinTM2) (input : A.Γ A.k₀ ≃ Bool) (output : A.Γ A.k₁ ≃ Bool) : FinTM2 where
  K := Slot A
  k₀ := .inl .raw
  k₁ := .inl .raw
  Γ := Alphabet A
  Λ := Label A.Λ
  main := .readWidth
  σ := Register A
  initialState := .inl none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions A input output

def tapes (A : FinTM2) (raw reversed : List Bool) (width : List Unit) (processed : List Bool)
    (reducer : ∀ k, List (A.Γ k)) : ∀ k, List (Alphabet A k)
  | .inl .raw => raw
  | .inl .reversed => reversed
  | .inl .width => width
  | .inl .processed => processed
  | .inr k => reducer k

def ready (A : FinTM2) (l : Label A.Λ) (raw reversed : List Bool) (width : List Unit) (processed : List Bool)
    (reducer : ∀ k, List (A.Γ k)) : Cfg A :=
  ⟨some l,.inl none,tapes A raw reversed width processed reducer⟩

end NPOracle.WitnessPreprocessingTM
