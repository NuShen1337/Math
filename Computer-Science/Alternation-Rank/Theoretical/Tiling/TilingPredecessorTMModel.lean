import Theoretical.Machines.Circuits.FormulaSpliceTMModel
import Theoretical.Machines.Core.StackPhaseLink
import Theoretical.Tiling.TilingLegalTMModel

namespace NPOracle.GridTiling.TilingPredecessorTM

open Turing

inductive Stack where
  | borrow (k : FormulaWireBlockTM.Stack)
  | atom (k : FormulaWireBlockTM.Stack)
  | splice (k : FormulaSpliceTM.Stack)
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .borrow k | .atom k => FormulaWireBlockTM.Alphabet k
  | .splice k => FormulaSpliceTM.Alphabet k

inductive Label where
  | borrow (l : FormulaWireBlockTM.Label)
  | atom (l : FormulaWireBlockTM.Label)
  | splice (l : FormulaSpliceTM.Label)
  | afterBorrow | afterAtom | done
  deriving DecidableEq, Fintype

abbrev Register := FormulaWireBlockTM.Register ⊕ FormulaSpliceTM.Register
abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Tapes := (k : Stack) → List (Alphabet k)

def borrowPhase :
    StackPhaseLink.Phase FormulaWireBlockTM.Alphabet FormulaWireBlockTM.Label FormulaWireBlockTM.Register
      Alphabet Label Register where
  slot := .borrow
  alphabet _ := rfl
  load := Sum.elim id fun _ => FormulaWireBlockTM.clear
  save := .inl
  label := .borrow
  stop := .afterBorrow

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
    | .argument .second => .borrow .output
    | k => .splice k
  alphabet k := by cases k with | argument f => cases f <;> rfl | _ => rfl
  load := Sum.elim (fun _ => none) id
  save := .inr
  label := .splice
  stop := .done

def literalPieces (bits : List Bool) : List FormulaSpliceTM.Piece := bits.map .literal

def xorPattern : List FormulaSpliceTM.Piece :=
  literalPieces (TilingLegalTM.orPair ++ TilingComparisonTM.pairHeader ++ TilingLegalTM.negTag) ++
    [.copy .first, .copy .second] ++ literalPieces TilingComparisonTM.pairHeader ++ [.copy .first] ++
    literalPieces TilingLegalTM.negTag ++ [.copy .second]

def pushPattern : List FormulaSpliceTM.Piece → Code → Code
  | [], tail => tail
  | p :: ps, tail => pushPattern ps (.push (.splice .pattern) (fun _ => p) tail)

def discardHeader : Nat → Code → Code
  | 0, tail => tail
  | n + 1, tail => .pop (.atom .output) (fun r _ => r) (discardHeader n tail)

def instructions : Label → Code
  | .borrow l => StackPhaseLink.code borrowPhase (FormulaWireBlockTM.instructions l)
  | .atom l => StackPhaseLink.code atomPhase (FormulaWireBlockTM.instructions l)
  | .splice l => StackPhaseLink.code splicePhase (FormulaSpliceTM.instructions l)
  | .afterBorrow => .goto fun _ => .atom .begin
  | .afterAtom =>
    discardHeader 5 (pushPattern xorPattern (.load (fun _ => .inr none) (.goto fun _ => .splice .read)))
  | .done => .halt

def machine : FinTM2 where
  K := Stack
  k₀ := .borrow .bound
  k₁ := .splice .output
  Γ := Alphabet
  Λ := Label
  main := .borrow (.collectFront .borrow)
  σ := Register
  initialState := .inl FormulaWireBlockTM.clear
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

def spliceTapes (s : FormulaSpliceTM.Tapes) : (k : FormulaSpliceTM.Stack) → List (FormulaSpliceTM.Alphabet k)
  | .argument .first | .argument .second => []
  | k => (FormulaSpliceTM.ready .read s).stk k

def tapes (b a : FormulaWireBlockTM.Cfg) (s : FormulaSpliceTM.Tapes := {}) : Tapes
  | .borrow k => b.stk k
  | .atom k => a.stk k
  | .splice k => spliceTapes s k

def borrowStart (base : Nat) {w : Nat} (pos : Fin w) : FormulaWireBlockTM.Cfg :=
  FormulaWireBlockTM.startMasked .borrow base (pos.val + 1) (List.ofFn (fun _ : Fin w => false))

def atomStart (base pos : Nat) : FormulaWireBlockTM.Cfg :=
  FormulaWireBlockTM.start (base + pos) [some true]

def start (base : Nat) {w : Nat} (pos : Fin w) : Cfg :=
  ⟨some (.borrow (.collectFront .borrow)), .inl FormulaWireBlockTM.clear,
    tapes (borrowStart base pos) (atomStart base pos.val)⟩

def timeBound (base w : Nat) : Nat := 1000 * (base + w + 1)^2

end NPOracle.GridTiling.TilingPredecessorTM
