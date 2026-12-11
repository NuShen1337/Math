import Theoretical.Machines.SAT.SATWitnessPreparationTMModel

namespace NPOracle.SATWitnessVerificationTM

open Turing

noncomputable section

inductive Stack where
  | prepare (k : SATWitnessPreparationTM.Stack) | evaluate (k : RawCircuitTM.Stack)
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .prepare k => SATWitnessPreparationTM.Alphabet k
  | .evaluate k => RawCircuitTM.Alphabet k

inductive Label where
  | prepare (l : SATWitnessPreparationTM.Label) | handoff
  | evaluate (l : RawCircuitTM.Label) | finish
  deriving DecidableEq, Fintype

abbrev Register := SATWitnessPreparationTM.Register ⊕ RawCircuitTM.Register
abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Tapes := ∀ k : Stack, List (Alphabet k)

def prepare : StackPhaseLink.Phase SATWitnessPreparationTM.Alphabet SATWitnessPreparationTM.Label
    SATWitnessPreparationTM.Register Alphabet Label Register where
  slot := .prepare
  alphabet _ := rfl
  load := Sum.elim id (fun _ => {})
  save := .inl
  label := .prepare
  stop := .handoff

def evaluationSlot : RawCircuitTM.Stack → Stack
  | .compiler .source => .prepare .output
  | k => .evaluate k

def evaluate : StackPhaseLink.Phase RawCircuitTM.Alphabet RawCircuitTM.Label RawCircuitTM.Register
    Alphabet Label Register where
  slot := evaluationSlot
  alphabet k := by cases k with | compiler j => cases j <;> rfl | _ => rfl
  load := Sum.elim (fun _ => RawCircuitTM.clear) id
  save := .inr
  label := .evaluate
  stop := .finish

def instructions : Label → Code
  | .prepare l => StackPhaseLink.code prepare (SATWitnessPreparationTM.instructions l)
  | .handoff => .branch (fun r => (prepare.load r).valid)
      (.load (fun _ => .inr RawCircuitTM.clear) (.goto fun _ => .evaluate .inputWidth)) .halt
  | .evaluate l => StackPhaseLink.code evaluate (RawCircuitTM.instructions l)
  | .finish => .peek (.prepare .output) (fun _ b => .inl { valid := b.isSome })
      (.branch (fun r => (prepare.load r).valid) (.pop (.evaluate .results) (fun r _ => r) .halt) .halt)

def machine : FinTM2 where
  K := Stack
  k₀ := .prepare .query
  k₁ := .evaluate .results
  Γ := Alphabet
  Λ := Label
  main := .prepare .width
  σ := Register
  initialState := .inl {}
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

def empty : Tapes := fun _ => []

def start (query witness : List Bool) : Cfg :=
  StackPhaseLink.image prepare empty (SATWitnessPreparationTM.start query witness)

def timeBound (length : Nat) : Nat := SATQueryCertificate.checkClock length + 6*length+5

end

end NPOracle.SATWitnessVerificationTM
