import Theoretical.Hierarchy.Advice.AdaptiveSATRowSelectModel
import Theoretical.Hierarchy.Advice.AdaptiveTapeXorTMModel

namespace NPOracle.AdaptiveSATShiftTM

open Turing AdaptiveSATBlocks

inductive Aux where
  | tape | reversed | output
  deriving DecidableEq

instance : Fintype Aux := Fintype.ofList [.tape, .reversed, .output] (by intro k; cases k <;> simp)

abbrev Stack := AdaptiveSATRowSelect.Stack ⊕ Aux
abbrev Label := AdaptiveSATRowSelect.Label ⊕ (AdaptiveTapeXorTM.Label ⊕ Bool)
abbrev Register := AdaptiveSATRowSelect.Register ⊕ AdaptiveTapeXorTM.Register

abbrev Alphabet : Stack → Type
  | .inl k => AdaptiveSATRowSelect.Alphabet k
  | .inr _ => Bool

abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Tapes := ∀ k : Stack, List (Alphabet k)

def rowPhase : StackPhaseLink.Phase AdaptiveSATRowSelect.Alphabet AdaptiveSATRowSelect.Label AdaptiveSATRowSelect.Register
    Alphabet Label Register where
  slot := .inl
  alphabet _ := rfl
  label := .inl
  stop := .inr (.inr false)
  load := Sum.elim id (fun _ => .inl none)
  save := .inl

def xorSlot : AdaptiveTapeXorTM.Stack → Stack
  | .tape => .inr .tape
  | .translate => .inl (.inr .output)
  | .reversed => .inr .reversed
  | .output => .inr .output

def xorPhase : StackPhaseLink.Phase (fun _ : AdaptiveTapeXorTM.Stack => Bool) AdaptiveTapeXorTM.Label AdaptiveTapeXorTM.Register
    Alphabet Label Register where
  slot := xorSlot
  alphabet k := by cases k <;> rfl
  label := fun l => .inr (.inl l)
  stop := .inr (.inr true)
  load := Sum.elim (fun _ => {}) id
  save := .inr

def instructions : Label → Code
  | .inl l => StackPhaseLink.code rowPhase (AdaptiveSATRowSelect.instructions l)
  | .inr (.inl l) => StackPhaseLink.code xorPhase (AdaptiveTapeXorTM.instructions l)
  | .inr (.inr false) => .load (fun _ => .inr {}) (.goto fun _ => .inr (.inl .xorBits))
  | .inr (.inr true) => .halt

def machine : FinTM2 where
  K := Stack
  Γ := Alphabet
  Λ := Label
  σ := Register
  k₀ := .inl (.inr .source)
  k₁ := .inr .output
  main := .inl (.inl .scan)
  initialState := .inl (.inl none)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

def source (random : List Bool) : Tapes
  | .inr .tape => random
  | _ => []

noncomputable def start (mask table random : List Bool) (width : Nat) : Cfg :=
  StackPhaseLink.image rowPhase (source random) (AdaptiveSATRowSelect.start mask table width)

def timeBound (rows width : Nat) := AdaptiveSATRowSelect.timeBound rows width + 2 * (width + 1) + 2

def packed (s : Layout) (tapes : AdaptiveSATBlocks.Tapes s) : List Bool :=
  List.ofFn fun i : Fin s.tapeSize =>
    let p := finProdFinEquiv.symm i
    finTwoEquiv (coinCode.symm (tapes p.1 p.2))

end NPOracle.AdaptiveSATShiftTM
