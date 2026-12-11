import Theoretical.Tiling.TilingEqualityFlagsTMModel
import Theoretical.Tiling.TilingPairRequestsTMModel
import Theoretical.Machines.Core.StackPhaseLink

namespace NPOracle.GridTiling.TilingPairScheduleTM

open Turing ThresholdEncoding

inductive Stack where
  | flags (k : TilingEqualityFlagsTM.Stack)
  | pair (k : TilingPairRequestsTM.Stack)
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .flags k => TilingEqualityFlagsTM.Alphabet k
  | .pair k => TilingPairRequestsTM.Alphabet k

inductive Label where
  | flags (l : TilingEqualityFlagsTM.Label)
  | pair (l : TilingPairRequestsTM.Label)
  | enterPairs
  | done
  deriving DecidableEq, Fintype

abbrev Register := Bool ⊕ TilingPairRequestsTM.Register
abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Tapes := (k : Stack) → List (Alphabet k)

def flagsPhase : StackPhaseLink.Phase TilingEqualityFlagsTM.Alphabet TilingEqualityFlagsTM.Label Bool
    Alphabet Label Register where
  slot := .flags
  alphabet _ := rfl
  load := Sum.elim id fun _ => false
  save := .inl
  label := .flags
  stop := .enterPairs

def pairPhase : StackPhaseLink.Phase TilingPairRequestsTM.Alphabet TilingPairRequestsTM.Label
    TilingPairRequestsTM.Register Alphabet Label Register where
  slot
    | .rowFlags => .flags .rows
    | .colFlags => .flags .columns
    | k => .pair k
  alphabet k := by cases k <;> rfl
  load := Sum.elim (fun _ => {}) id
  save := .inr
  label := .pair
  stop := .done

def instructions : Label → Code
  | .flags l => StackPhaseLink.code flagsPhase (TilingEqualityFlagsTM.instructions l)
  | .pair l => StackPhaseLink.code pairPhase (TilingPairRequestsTM.instructions l)
  | .enterPairs => .load (fun _ => .inr {}) (.goto fun _ => .pair .row)
  | .done => .halt

def machine : FinTM2 where
  K := Stack
  k₀ := .pair .rules
  k₁ := .pair .output
  Γ := Alphabet
  Λ := Label
  main := .flags (.emit .after)
  σ := Register
  initialState := .inl false
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

def frame (f : TilingEqualityFlagsTM.Cfg) (rules : List Bool) : Tapes
  | .flags k => f.stk k
  | .pair .rules => rules
  | .pair _ => []

def start {w d : Nat} (T : Instance w d) (m : Matching) (tile : Fin d) (tail : List Bool) : Cfg :=
  let f := TilingEqualityFlagsTM.start tile.val (d - tile.val - 1)
  ⟨some (.flags (.emit .after)), .inl false, frame f (encodeTable (permitted T m.1) ++ tail)⟩

def timeBound (d : Nat) : Nat := 10 * (d+1)^2

end NPOracle.GridTiling.TilingPairScheduleTM
