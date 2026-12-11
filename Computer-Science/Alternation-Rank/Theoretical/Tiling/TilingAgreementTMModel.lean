import Theoretical.Tiling.TilingPredecessorTMModel

namespace NPOracle.GridTiling.TilingAgreementTM

open Turing

inductive Stack where
  | atom (k : FormulaWireBlockTM.Stack)
  | splice (k : FormulaSpliceTM.Stack)
  | body
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .atom k => FormulaWireBlockTM.Alphabet k
  | .splice k => FormulaSpliceTM.Alphabet k
  | .body => Bool

inductive Label where
  | atom (l : FormulaWireBlockTM.Label)
  | afterAtom
  | splice (l : FormulaSpliceTM.Label)
  | done
  deriving DecidableEq, Fintype

abbrev Register := FormulaWireBlockTM.Register ⊕ FormulaSpliceTM.Register
abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Tapes := (k : Stack) → List (Alphabet k)

def atomPhase :
    StackPhaseLink.Phase FormulaWireBlockTM.Alphabet FormulaWireBlockTM.Label FormulaWireBlockTM.Register
      Alphabet Label Register where
  slot := .atom
  alphabet _ := rfl
  load := Sum.elim id fun _ => FormulaWireBlockTM.clear
  save := .inl
  label := .atom
  stop := .afterAtom

def splicePhase :
    StackPhaseLink.Phase FormulaSpliceTM.Alphabet FormulaSpliceTM.Label FormulaSpliceTM.Register
      Alphabet Label Register where
  slot
    | .argument .first => .atom .output
    | .argument .second => .body
    | k => .splice k
  alphabet k := by cases k with | argument f => cases f <;> rfl | _ => rfl
  load := Sum.elim (fun _ => none) id
  save := .inr
  label := .splice
  stop := .done

def agreementPattern : List FormulaSpliceTM.Piece :=
  TilingPredecessorTM.literalPieces (TilingLegalTM.orPair ++ TilingComparisonTM.pairHeader) ++
    [.copy .first, .copy .second] ++
    TilingPredecessorTM.literalPieces (TilingComparisonTM.pairHeader ++ TilingLegalTM.negTag) ++
    [.copy .first] ++ TilingPredecessorTM.literalPieces TilingLegalTM.negTag ++ [.copy .second]

def loadPattern : List FormulaSpliceTM.Piece → Code → Code
  | [], tail => tail
  | p :: ps, tail => loadPattern ps (.push (.splice .pattern) (fun _ => p) tail)

def discardHeader : Nat → Code → Code
  | 0, tail => tail
  | n + 1, tail => .pop (.atom .output) (fun r _ => r) (discardHeader n tail)

def instructions : Label → Code
  | .atom l => StackPhaseLink.code atomPhase (FormulaWireBlockTM.instructions l)
  | .afterAtom =>
    discardHeader 5 (loadPattern agreementPattern (.load (fun _ => .inr none) (.goto fun _ => .splice .read)))
  | .splice l => StackPhaseLink.code splicePhase (FormulaSpliceTM.instructions l)
  | .done => .halt

def machine : FinTM2 where
  K := Stack
  k₀ := .body
  k₁ := .splice .output
  Γ := Alphabet
  Λ := Label
  main := .atom .begin
  σ := Register
  initialState := .inl FormulaWireBlockTM.clear
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

def spliceTapes (s : FormulaSpliceTM.Tapes) : (k : FormulaSpliceTM.Stack) → List (FormulaSpliceTM.Alphabet k)
  | .argument .first | .argument .second => []
  | k => (FormulaSpliceTM.ready .read s).stk k

def tapes (atom : FormulaWireBlockTM.Cfg) (body : List Bool) (s : FormulaSpliceTM.Tapes := {}) : Tapes
  | .atom k => atom.stk k
  | .body => body
  | .splice k => spliceTapes s k

def start (i : Nat) (body : List Bool) : Cfg :=
  ⟨some (.atom .begin), .inl FormulaWireBlockTM.clear, tapes (FormulaWireBlockTM.start i [some true]) body⟩

def timeBound (i length : Nat) : Nat := 300 * (i + length + 1)

end NPOracle.GridTiling.TilingAgreementTM
