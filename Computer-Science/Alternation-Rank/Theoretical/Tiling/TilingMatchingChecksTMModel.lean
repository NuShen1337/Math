import Theoretical.Tiling.TilingPairScheduleTMModel
import Theoretical.Tiling.TilingCheckStreamTMModel

namespace NPOracle.GridTiling.TilingMatchingChecksTM

open Turing

inductive Stack where
  | schedule (k : TilingPairScheduleTM.Stack)
  | stream (k : TilingCheckStreamTM.Stack)
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .schedule k => TilingPairScheduleTM.Alphabet k
  | .stream k => TilingCheckStreamTM.Alphabet k

inductive Label where
  | schedule (l : TilingPairScheduleTM.Label)
  | stream (l : TilingCheckStreamTM.Label)
  | afterSchedule | done
  deriving DecidableEq, Fintype

abbrev Register := TilingPairScheduleTM.Register ⊕ TilingCheckStreamTM.Register
abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Tapes := (k : Stack) → List (Alphabet k)

def schedulePhase : StackPhaseLink.Phase TilingPairScheduleTM.Alphabet TilingPairScheduleTM.Label
    TilingPairScheduleTM.Register Alphabet Label Register where
  slot := .schedule
  alphabet _ := rfl
  load := Sum.elim id fun _ => .inl false
  save := .inl
  label := .schedule
  stop := .afterSchedule

def streamPhase : StackPhaseLink.Phase TilingCheckStreamTM.Alphabet TilingCheckStreamTM.Label
    TilingCheckStreamTM.Register Alphabet Label Register where
  slot
    | .tests => .schedule (.pair .output)
    | k => .stream k
  alphabet k := by cases k <;> rfl
  load := Sum.elim (fun _ => {}) id
  save := .inr
  label := .stream
  stop := .done

def instructions : Label → Code
  | .schedule l => StackPhaseLink.code schedulePhase (TilingPairScheduleTM.instructions l)
  | .stream l => StackPhaseLink.code streamPhase (TilingCheckStreamTM.instructions l)
  | .afterSchedule => .load (fun _ => .inr {}) (.goto fun _ => .stream .test)
  | .done => .halt

def machine : FinTM2 where
  K := Stack
  k₀ := .schedule (.pair .rules)
  k₁ := .stream .output
  Γ := Alphabet
  Λ := Label
  main := .schedule (.flags (.emit .after))
  σ := Register
  initialState := .inl (.inl false)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

def tapes (s : TilingPairScheduleTM.Cfg) (c : TilingCheckStreamTM.Cfg) : Tapes
  | .schedule k => s.stk k
  | .stream .tests => []
  | .stream k => c.stk k

def start {w d : Nat} (T : Instance w d) (m : Matching) (tile : Fin d) (tail : List Bool)
    (predicates : Bool → List Bool) (i : Nat) : Cfg :=
  ⟨some (.schedule (.flags (.emit .after))), .inl (.inl false),
    tapes (TilingPairScheduleTM.start T m tile tail) (TilingCheckStreamTM.start predicates i [])⟩

def timeBound (d i incoming outgoing : Nat) : Nat :=
  TilingPairScheduleTM.timeBound d + 300*(d*d+1+80*(d*d)*(i+d*d+incoming+outgoing+4)) + 2

end NPOracle.GridTiling.TilingMatchingChecksTM
