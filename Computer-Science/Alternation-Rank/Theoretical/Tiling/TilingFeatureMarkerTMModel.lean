import Theoretical.Tiling.TilingLocalTestTMModel
import Theoretical.Tiling.TilingAgreementTMModel

namespace NPOracle.GridTiling.TilingFeatureMarkerTM

open Turing

inductive Marker where
  | real
  | presence (m : Matching)
  deriving DecidableEq, Fintype

def Marker.job : Marker → TilingLocalTestTM.Job
  | .real => ⟨(false,false), .literal true⟩
  | .presence m => ⟨m, .presence⟩

def Marker.feature {w : Nat} : Marker → Feature w
  | .real => .inl ()
  | .presence m => .inr (m, .inl ())

inductive Stack where
  | body (k : TilingLocalTestTM.Stack)
  | agreement (k : TilingAgreementTM.Stack)
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .body k => TilingLocalTestTM.Alphabet k
  | .agreement k => TilingAgreementTM.Alphabet k

inductive Label where
  | body (l : TilingLocalTestTM.Label)
  | agreement (l : TilingAgreementTM.Label)
  | afterBody | done
  deriving DecidableEq, Fintype

abbrev Register := TilingLocalTestTM.Register ⊕ TilingAgreementTM.Register
abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Tapes := (k : Stack) → List (Alphabet k)

def bodyPhase : StackPhaseLink.Phase TilingLocalTestTM.Alphabet TilingLocalTestTM.Label TilingLocalTestTM.Register
    Alphabet Label Register where
  slot := .body
  alphabet _ := rfl
  load := Sum.elim id fun _ => .inl none
  save := .inl
  label := .body
  stop := .afterBody

def agreementPhase : StackPhaseLink.Phase TilingAgreementTM.Alphabet TilingAgreementTM.Label
    TilingAgreementTM.Register Alphabet Label Register where
  slot
    | .body => .body (.splice .output)
    | k => .agreement k
  alphabet k := by cases k <;> rfl
  load := Sum.elim (fun _ => .inl FormulaWireBlockTM.clear) id
  save := .inr
  label := .agreement
  stop := .done

def instructions : Label → Code
  | .body l => StackPhaseLink.code bodyPhase (TilingLocalTestTM.instructions l)
  | .agreement l => StackPhaseLink.code agreementPhase (TilingAgreementTM.instructions l)
  | .afterBody => .load (fun _ => .inr (.inl FormulaWireBlockTM.clear)) (.goto fun _ => .agreement (.atom .begin))
  | .done => .halt

def machine : FinTM2 where
  K := Stack
  k₀ := .body (.edge false (.legal (.inl (.word .side))))
  k₁ := .agreement (.splice .output)
  Γ := Alphabet
  Λ := Label
  main := .body (.edge Marker.real.job false (.head ⟨(false, false), false⟩))
  σ := Register
  initialState := .inl (.inl none)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

def tapes (k : TilingLocalTestTM.Cfg) (a : TilingAgreementTM.Cfg) : Tapes
  | .body j => k.stk j
  | .agreement .body => []
  | .agreement j => a.stk j

def slot (w d : Nat) (mark : Marker) : Fin (Fintype.card (Feature w)) :=
  (standardLayout w d).feature mark.feature

def slotWire (w d : Nat) (mark : Marker) : Nat := w + w + 1 + (slot w d mark).val

def start (mark : Marker) (w i : Nat) (words : TilingLegalTM.Bound → List Bool) : Cfg :=
  ⟨some (.body (.edge mark.job false (.head ⟨mark.job.matching, false⟩))), .inl (.inl none),
    tapes (TilingLocalTestTM.start mark.job w words) (TilingAgreementTM.start i [])⟩

def timeBound (w i : Nat) : Nat :=
  TilingLocalTestTM.timeBound w + TilingAgreementTM.timeBound i (500*(w+1)^3) + 2

end NPOracle.GridTiling.TilingFeatureMarkerTM
