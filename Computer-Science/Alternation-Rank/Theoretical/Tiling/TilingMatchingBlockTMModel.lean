import Theoretical.Tiling.TilingMatchingChecksTMModel
import Theoretical.Tiling.TilingEdgeTMModel

namespace NPOracle.GridTiling.TilingMatchingBlockTM

open Turing

inductive Stack where
  | edge (incoming : Bool) (k : TilingEdgeTM.Stack)
  | checks (k : TilingMatchingChecksTM.Stack)
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .edge _ k => TilingEdgeTM.Alphabet k
  | .checks k => TilingMatchingChecksTM.Alphabet k

inductive Label where
  | edge (m : Matching) (incoming : Bool) (l : TilingEdgeTM.Label)
  | afterEdge (m : Matching) (incoming : Bool)
  | checks (l : TilingMatchingChecksTM.Label)
  | done
  deriving DecidableEq, Fintype

abbrev Register := Option Bool ⊕ TilingMatchingChecksTM.Register
abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Tapes := (k : Stack) → List (Alphabet k)

def edgePhase (m : Matching) (incoming : Bool) :
    StackPhaseLink.Phase TilingEdgeTM.Alphabet TilingEdgeTM.Label (Option Bool) Alphabet Label Register where
  slot := .edge incoming
  alphabet _ := rfl
  load := Sum.elim id fun _ => none
  save := .inl
  label := .edge m incoming
  stop := .afterEdge m incoming

def checksPhase :
    StackPhaseLink.Phase TilingMatchingChecksTM.Alphabet TilingMatchingChecksTM.Label
      TilingMatchingChecksTM.Register Alphabet Label Register where
  slot
    | .stream (.predicate incoming) => .edge incoming (.legal (.inl .output))
    | k => .checks k
  alphabet k := by cases k with | stream k => cases k <;> rfl | _ => rfl
  load := Sum.elim (fun _ => .inl (.inl false)) id
  save := .inr
  label := .checks
  stop := .done

def instructions : Label → Code
  | .edge m inc l => StackPhaseLink.code (edgePhase m inc) (TilingEdgeTM.instructions l)
  | .afterEdge m false => .goto fun _ => .edge m true (.head ⟨m, true⟩)
  | .afterEdge _ true => .load (fun _ => .inr (.inl (.inl false))) (.goto fun _ =>
      .checks (.schedule (.flags (.emit .after))))
  | .checks l => StackPhaseLink.code checksPhase (TilingMatchingChecksTM.instructions l)
  | .done => .halt

def machine : FinTM2 where
  K := Stack
  k₀ := .checks (.schedule (.pair .rules))
  k₁ := .checks (.stream .output)
  Γ := Alphabet
  Λ := Label
  main := .edge (false, false) false (.head ⟨(false, false), false⟩)
  σ := Register
  initialState := .inl none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

def checksTapes (k₀ : TilingMatchingChecksTM.Cfg) :
    (k : TilingMatchingChecksTM.Stack) → List (TilingMatchingChecksTM.Alphabet k)
  | .stream (.predicate _) => []
  | k => k₀.stk k

def tapes (edge : Bool → TilingEdgeTM.Cfg) (checks : TilingMatchingChecksTM.Cfg) : Tapes
  | .edge inc k => (edge inc).stk k
  | .checks k => checksTapes checks k

def edgeStart (m : Matching) (w : Nat) (words : TilingLegalTM.Bound → List Bool) (inc : Bool) : TilingEdgeTM.Cfg :=
  TilingEdgeTM.start ⟨m, inc⟩ w words

def start {w d : Nat} (T : Instance w d) (m : Matching) (tile : Fin d) (tail : List Bool)
    (words : TilingLegalTM.Bound → List Bool) : Cfg :=
  ⟨some (.edge m false (.head ⟨m, false⟩)), .inl none,
    tapes (edgeStart m w words) (TilingMatchingChecksTM.start T m tile tail (fun _ => []) (TilingCheckStreamTM.firstWire w d m))⟩

def edgeLength (w : Nat) : Nat := 30 + 40*(w+1) + 3*(w+4+50*w*(w+1)^2)

def timeBound (w d : Nat) (m : Matching) : Nat :=
  2*TilingEdgeTM.timeBound w +
    TilingMatchingChecksTM.timeBound d (TilingCheckStreamTM.firstWire w d m) (edgeLength w) (edgeLength w) + 3

end NPOracle.GridTiling.TilingMatchingBlockTM
