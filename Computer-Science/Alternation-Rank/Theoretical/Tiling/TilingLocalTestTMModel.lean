import Theoretical.Tiling.TilingEdgeTMModel
import Theoretical.Machines.Circuits.FormulaSpliceTMModel

namespace NPOracle.GridTiling.TilingLocalTestTM

open Turing

inductive Test where
  | presence
  | forbidden (permitted atSource notAtTarget : Bool)
  | literal (value : Bool)
  deriving DecidableEq, Fintype

structure Job where
  matching : Matching
  test : Test
  deriving DecidableEq, Fintype

def checkJob {w d : Nat} (T : Instance w d) (tile : Fin d) : Check d → Job
  | .inl a => ⟨(false, false), .literal (tile == a)⟩
  | .inr (m, a, b) => ⟨m, .forbidden (permitted T m.1 a b) (tile == a) (!(tile == b))⟩

inductive Stack where
  | edge (incoming : Bool) (k : TilingEdgeTM.Stack)
  | splice (k : FormulaSpliceTM.Stack)
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .edge _ k => TilingEdgeTM.Alphabet k
  | .splice k => FormulaSpliceTM.Alphabet k

inductive Label where
  | edge (job : Job) (incoming : Bool) (l : TilingEdgeTM.Label)
  | afterEdge (job : Job) (incoming : Bool)
  | splice (l : FormulaSpliceTM.Label)
  | done
  deriving DecidableEq, Fintype

abbrev Register := Option Bool ⊕ FormulaSpliceTM.Register
abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Tapes := (k : Stack) → List (Alphabet k)

def edgePhase (job : Job) (incoming : Bool) :
    StackPhaseLink.Phase TilingEdgeTM.Alphabet TilingEdgeTM.Label (Option Bool) Alphabet Label Register where
  slot := .edge incoming
  alphabet _ := rfl
  load := Sum.elim id fun _ => none
  save := .inl
  label := .edge job incoming
  stop := .afterEdge job incoming

def splicePhase :
    StackPhaseLink.Phase FormulaSpliceTM.Alphabet FormulaSpliceTM.Label FormulaSpliceTM.Register
      Alphabet Label Register where
  slot
    | .argument .first => .edge true (.legal (.inl .output))
    | .argument .second => .edge false (.legal (.inl .output))
    | k => .splice k
  alphabet k := by cases k with | argument f => cases f <;> rfl | _ => rfl
  load := Sum.elim (fun _ => none) id
  save := .inr
  label := .splice
  stop := .done

def literals (bits : List Bool) : List FormulaSpliceTM.Piece := bits.map .literal

def Test.pattern : Test → List FormulaSpliceTM.Piece
  | .presence => literals TilingLegalTM.orPair ++ [.copy .first, .copy .second]
  | .forbidden true _ _ => literals (TilingFormulaEncoding.literal false)
  | .forbidden false yes no =>
    literals (TilingLegalTM.orPair ++ TilingComparisonTM.pairHeader) ++ [.copy .second] ++
      literals (TilingFormulaEncoding.literal yes ++ TilingComparisonTM.pairHeader) ++ [.copy .first] ++
      literals (TilingFormulaEncoding.literal no)
  | .literal b => literals (TilingFormulaEncoding.literal b)

def Test.result (test : Test) (incoming outgoing : List Bool) : List Bool :=
  match test with
  | .presence => TilingFormulaEncoding.either incoming outgoing
  | .forbidden true _ _ => TilingFormulaEncoding.literal false
  | .forbidden false yes no =>
    TilingFormulaEncoding.either (TilingFormulaEncoding.both outgoing (TilingFormulaEncoding.literal yes))
      (TilingFormulaEncoding.both incoming (TilingFormulaEncoding.literal no))
  | .literal b => TilingFormulaEncoding.literal b

def pushPattern : List FormulaSpliceTM.Piece → Code → Code
  | [], tail => tail
  | p :: ps, tail => pushPattern ps (.push (.splice .pattern) (fun _ => p) tail)

def instructions : Label → Code
  | .edge job inc l => StackPhaseLink.code (edgePhase job inc) (TilingEdgeTM.instructions l)
  | .afterEdge job false => .goto fun _ => .edge job true (.head ⟨job.matching, true⟩)
  | .afterEdge job true =>
    pushPattern job.test.pattern (.load (fun _ => .inr none) (.goto fun _ => .splice .read))
  | .splice l => StackPhaseLink.code splicePhase (FormulaSpliceTM.instructions l)
  | .done => .halt

def machine : FinTM2 where
  K := Stack
  k₀ := .edge false (.legal (.inl (.word .side)))
  k₁ := .splice .output
  Γ := Alphabet
  Λ := Label
  main := .edge ⟨(false, false), .presence⟩ false (.head ⟨(false, false), false⟩)
  σ := Register
  initialState := .inl none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

def spliceTapes (s : FormulaSpliceTM.Tapes) : (k : FormulaSpliceTM.Stack) → List (FormulaSpliceTM.Alphabet k)
  | .argument .first | .argument .second => []
  | k => (FormulaSpliceTM.ready .read s).stk k

def tapes (e : Bool → TilingEdgeTM.Cfg) (s : FormulaSpliceTM.Tapes := {}) : Tapes
  | .edge inc k => (e inc).stk k
  | .splice k => spliceTapes s k

def incomingStart (job : Job) (w : Nat) (words : TilingLegalTM.Bound → List Bool) (inc : Bool) : TilingEdgeTM.Cfg :=
  TilingEdgeTM.start ⟨job.matching, inc⟩ w words

def start (job : Job) (w : Nat) (words : TilingLegalTM.Bound → List Bool) : Cfg :=
  ⟨some (.edge job false (.head ⟨job.matching, false⟩)), .inl none, tapes (incomingStart job w words)⟩

def timeBound (w : Nat) : Nat := 6000 * (w+1)^3

end NPOracle.GridTiling.TilingLocalTestTM
