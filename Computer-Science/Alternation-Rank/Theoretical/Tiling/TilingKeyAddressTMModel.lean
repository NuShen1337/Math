import Theoretical.Tiling.TilingPredecessorTMModel
import Theoretical.Tiling.TilingEdgeTMModel

namespace NPOracle.GridTiling.TilingKeyAddressTM

open Turing

inductive Stack where
  | edge (k : TilingEdgeTM.Stack)
  | previous (k : TilingPredecessorTM.Stack)
  | splice (k : FormulaSpliceTM.Stack)
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .edge k => TilingEdgeTM.Alphabet k
  | .previous k => TilingPredecessorTM.Alphabet k
  | .splice k => FormulaSpliceTM.Alphabet k

inductive Label where
  | edge (affected : Bool) (l : TilingEdgeTM.Label)
  | previous (affected : Bool) (l : TilingPredecessorTM.Label)
  | afterEdge (affected : Bool)
  | afterPrevious (affected : Bool)
  | splice (l : FormulaSpliceTM.Label)
  | done
  deriving DecidableEq, Fintype

abbrev Register := TilingPredecessorTM.Register ⊕ (Option Bool ⊕ FormulaSpliceTM.Register)
abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Tapes := (k : Stack) → List (Alphabet k)

def edgePhase (affected : Bool) :
    StackPhaseLink.Phase TilingEdgeTM.Alphabet TilingEdgeTM.Label (Option Bool) Alphabet Label Register where
  slot := .edge
  alphabet _ := rfl
  load := Sum.elim (fun _ => none) (Sum.elim id fun _ => none)
  save := fun r => .inr (.inl r)
  label := .edge affected
  stop := .afterEdge affected

def previousPhase (affected : Bool) :
    StackPhaseLink.Phase TilingPredecessorTM.Alphabet TilingPredecessorTM.Label TilingPredecessorTM.Register
      Alphabet Label Register where
  slot := .previous
  alphabet _ := rfl
  load := Sum.elim id (fun _ => .inl FormulaWireBlockTM.clear)
  save := .inl
  label := .previous affected
  stop := .afterPrevious affected

def splicePhase :
    StackPhaseLink.Phase FormulaSpliceTM.Alphabet FormulaSpliceTM.Label FormulaSpliceTM.Register
      Alphabet Label Register where
  slot
    | .argument .first => .edge (.legal (.inl .output))
    | .argument .second => .previous (.splice .output)
    | .argument .third => .previous (.atom .output)
    | k => .splice k
  alphabet k := by cases k with | argument f => cases f <;> rfl | _ => rfl
  load := Sum.elim (fun _ => none) (Sum.elim (fun _ => none) id)
  save := fun r => .inr (.inr r)
  label := .splice
  stop := .done

def selectedPattern : List FormulaSpliceTM.Piece :=
  TilingPredecessorTM.literalPieces (TilingLegalTM.orPair ++ TilingComparisonTM.pairHeader) ++
    [.copy .first, .copy .second] ++
    TilingPredecessorTM.literalPieces (TilingComparisonTM.pairHeader ++ TilingLegalTM.negTag) ++
    [.copy .first, .copy .third]

def pattern (affected : Bool) : List FormulaSpliceTM.Piece :=
  if affected then selectedPattern else [.copy .third]

def pushPattern : List FormulaSpliceTM.Piece → Code → Code
  | [], tail => tail
  | p :: ps, tail => pushPattern ps (.push (.splice .pattern) (fun _ => p) tail)

def instructions : Label → Code
  | .edge a l => StackPhaseLink.code (edgePhase a) (TilingEdgeTM.instructions l)
  | .previous a l => StackPhaseLink.code (previousPhase a) (TilingPredecessorTM.instructions l)
  | .splice l => StackPhaseLink.code splicePhase (FormulaSpliceTM.instructions l)
  | .afterEdge a => .load (fun _ => .inl (.inl FormulaWireBlockTM.clear))
      (.goto fun _ => .previous a (.borrow (.collectFront .borrow)))
  | .afterPrevious a =>
    pushPattern (pattern a) (.load (fun _ => .inr (.inr none)) (.goto fun _ => .splice .read))
  | .done => .halt

def machine : FinTM2 where
  K := Stack
  k₀ := .edge (.legal (.inl (.word .side)))
  k₁ := .splice .output
  Γ := Alphabet
  Λ := Label
  main := .edge false (.head ⟨(false, false), true⟩)
  σ := Register
  initialState := .inr (.inl none)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

def spliceTapes (s : FormulaSpliceTM.Tapes) : (k : FormulaSpliceTM.Stack) → List (FormulaSpliceTM.Alphabet k)
  | .argument _ => []
  | k => (FormulaSpliceTM.ready .read s).stk k

def tapes (e : TilingEdgeTM.Cfg) (p : TilingPredecessorTM.Cfg) (s : FormulaSpliceTM.Tapes := {}) : Tapes
  | .edge k => e.stk k
  | .previous k => p.stk k
  | .splice k => spliceTapes s k

def indexBase (w : Nat) (column : Bool) : Nat := if column then w else 0

def address {w : Nat} (column : Bool) (pos : Fin w) : Fin (w+w) :=
  if column then Fin.natAdd w pos else Fin.castAdd w pos

def affected (m : Matching) (column : Bool) : Bool := column != m.1

def start {w : Nat} (m : Matching) (column : Bool) (pos : Fin w) (words : TilingLegalTM.Bound → List Bool) : Cfg :=
  ⟨some (.edge (affected m column) (.head ⟨m, true⟩)), .inr (.inl none),
    tapes (TilingEdgeTM.start ⟨m, true⟩ w words) (TilingPredecessorTM.start (indexBase w column) pos)⟩

def timeBound (w : Nat) : Nat := 10000 * (w+1)^3

end NPOracle.GridTiling.TilingKeyAddressTM
