import Theoretical.Tiling.TilingEqualityFlagsTMModel
import Theoretical.Tiling.TilingCheckStreamTMModel
import Theoretical.Machines.Core.StackPhaseLink

namespace NPOracle.GridTiling.TilingIdentityChecksTM

open Turing

inductive Stack where
  | flags (k : TilingEqualityFlagsTM.Stack)
  | stream (k : TilingCheckStreamTM.Stack)
  | saved
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .flags k => TilingEqualityFlagsTM.Alphabet k
  | .stream k => TilingCheckStreamTM.Alphabet k
  | .saved => Bool

inductive Label where
  | flags (l : TilingEqualityFlagsTM.Label)
  | stream (l : TilingCheckStreamTM.Label)
  | afterFlags | read | restore | done
  deriving DecidableEq, Fintype

abbrev Register := TilingCheckStreamTM.Register ⊕ Option Bool
abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Tapes := (k : Stack) → List (Alphabet k)

def flagsPhase : StackPhaseLink.Phase TilingEqualityFlagsTM.Alphabet TilingEqualityFlagsTM.Label Bool
    Alphabet Label Register where
  slot := .flags
  alphabet _ := rfl
  load := Sum.elim (fun _ => false) (Option.getD · false)
  save := fun b => .inr (some b)
  label := .flags
  stop := .afterFlags

def streamPhase : StackPhaseLink.Phase TilingCheckStreamTM.Alphabet TilingCheckStreamTM.Label
    TilingCheckStreamTM.Register Alphabet Label Register where
  slot := .stream
  alphabet _ := rfl
  load := Sum.elim id (fun _ => {})
  save := .inl
  label := .stream
  stop := .done

def jump (l : Label) : Code := .load (fun _ => .inr none) (.goto fun _ => l)

def savedBit : Register → Option Bool := Sum.elim (fun _ => none) id

def instructions : Label → Code
  | .flags l => StackPhaseLink.code flagsPhase (TilingEqualityFlagsTM.instructions l)
  | .stream l => StackPhaseLink.code streamPhase (TilingCheckStreamTM.instructions l)
  | .afterFlags => jump .read
  | .read =>
    .pop (.flags .rows) (fun _ b => .inr b) (.branch (fun r => (savedBit r).isSome)
      (.push .saved (fun r => (savedBit r).getD false) (jump .read)) (jump .restore))
  | .restore =>
    .pop .saved (fun _ b => .inr b) (.branch (fun r => (savedBit r).isSome)
      (.push (.flags .rows) (fun r => (savedBit r).getD false)
        (.push (.stream .tests) (fun r => .literal ((savedBit r).getD false)) (jump .restore)))
      (.load (fun _ => .inl {}) (.goto fun _ => .stream .test)))
  | .done => .halt

def machine : FinTM2 where
  K := Stack
  k₀ := .flags (.count .before)
  k₁ := .stream .output
  Γ := Alphabet
  Λ := Label
  main := .flags (.emit .after)
  σ := Register
  initialState := .inr (some false)
  Γk₀Fin := inferInstanceAs (Fintype Unit)
  m := instructions

def tapes (f : TilingEqualityFlagsTM.Cfg) (c : TilingCheckStreamTM.Cfg) : Tapes
  | .flags k => f.stk k
  | .stream k => c.stk k
  | .saved => []

def start (before after i : Nat) : Cfg :=
  ⟨some (.flags (.emit .after)), .inr (some false),
    tapes (TilingEqualityFlagsTM.start before after) (TilingCheckStreamTM.start (fun _ => []) i [])⟩

def initialWire (w : Nat) : Nat := w+w+1+Fintype.card (Feature w)

def timeBound (d i : Nat) : Nat := 4*d+6+300*(d+1+80*d*(i+d+4))

end NPOracle.GridTiling.TilingIdentityChecksTM
