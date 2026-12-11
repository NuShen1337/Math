import Theoretical.Tiling.TilingKeyInputTMModel
import Theoretical.Tiling.TilingAgreementTMModel

namespace NPOracle.GridTiling.TilingKeyTestTM

open Turing

inductive Stack where
  | key (k : TilingKeyInputTM.Stack)
  | agreement (k : TilingAgreementTM.Stack)
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .key k => TilingKeyInputTM.Alphabet k
  | .agreement k => TilingAgreementTM.Alphabet k

inductive Label where
  | key (l : TilingKeyInputTM.Label)
  | agreement (l : TilingAgreementTM.Label)
  | afterKey | done
  deriving DecidableEq, Fintype

abbrev Register := TilingKeyInputTM.Register ⊕ TilingAgreementTM.Register
abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Tapes := (k : Stack) → List (Alphabet k)

def keyPhase : StackPhaseLink.Phase TilingKeyInputTM.Alphabet TilingKeyInputTM.Label TilingKeyInputTM.Register
    Alphabet Label Register where
  slot := .key
  alphabet _ := rfl
  load := Sum.elim id fun _ => .inr false
  save := .inl
  label := .key
  stop := .afterKey

def agreementPhase : StackPhaseLink.Phase TilingAgreementTM.Alphabet TilingAgreementTM.Label
    TilingAgreementTM.Register Alphabet Label Register where
  slot
    | .body => .key (.key (.splice .output))
    | k => .agreement k
  alphabet k := by cases k <;> rfl
  load := Sum.elim (fun _ => .inl FormulaWireBlockTM.clear) id
  save := .inr
  label := .agreement
  stop := .done

def instructions : Label → Code
  | .key l => StackPhaseLink.code keyPhase (TilingKeyInputTM.instructions l)
  | .agreement l => StackPhaseLink.code agreementPhase (TilingAgreementTM.instructions l)
  | .afterKey => .load (fun _ => .inr (.inl FormulaWireBlockTM.clear)) (.goto fun _ => .agreement (.atom .begin))
  | .done => .halt

def machine : FinTM2 where
  K := Stack
  k₀ := .key TilingKeyInputTM.width
  k₁ := .agreement (.splice .output)
  Γ := Alphabet
  Λ := Label
  main := .key (.copyWidth (false, false) false)
  σ := Register
  initialState := .inl (.inr false)
  Γk₀Fin := inferInstanceAs (Fintype Unit)
  m := instructions

def tapes (k : TilingKeyInputTM.Cfg) (a : TilingAgreementTM.Cfg) : Tapes
  | .key j => k.stk j
  | .agreement .body => []
  | .agreement j => a.stk j

def slot {w : Nat} (d : Nat) (m : Matching) (col : Bool) (pos : Fin w) : Fin (Fintype.card (Feature w)) :=
  (standardLayout w d).feature (.inr (m, .inr (TilingKeyAddressTM.address col pos)))

def slotWire {w : Nat} (d : Nat) (m : Matching) (col : Bool) (pos : Fin w) : Nat :=
  w + w + 1 + (slot d m col pos).val

def start {w : Nat} (m : Matching) (col : Bool) (pos : Fin w) (i : Nat)
    (words : TilingLegalTM.Bound → List Bool) : Cfg :=
  ⟨some (.key (.copyWidth m col)), .inl (.inr false),
    tapes (TilingKeyInputTM.start m col pos words) (TilingAgreementTM.start i [])⟩

def timeBound (w i : Nat) : Nat :=
  TilingKeyInputTM.timeBound w + TilingAgreementTM.timeBound i (500*(w+1)^3) + 2

end NPOracle.GridTiling.TilingKeyTestTM
