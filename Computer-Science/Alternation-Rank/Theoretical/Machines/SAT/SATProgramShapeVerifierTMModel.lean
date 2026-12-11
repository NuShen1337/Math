import Theoretical.Machines.Core.ProgramRawShapeTMModel
import Theoretical.Rank.RankWitnessPackTMModel

namespace NPOracle.SATProgramShapeVerifierTM

open Turing

inductive Control where
  | pack | verify | finish
  deriving DecidableEq

instance : Fintype Control := Fintype.ofList [.pack,.verify,.finish] (by intro c; cases c <;> simp)

abbrev Stack := ProgramRawShapeTM.Stack ⊕ (RankWitnessPackTM.Stack ⊕ RankVerifierTM.Stack)
abbrev Alphabet : Stack → Type
  | .inl k => ProgramRawShapeTM.Alphabet k
  | .inr (.inl k) => RankWitnessPackTM.Alphabet k
  | .inr (.inr k) => RankVerifierTM.Alphabet k
abbrev Label := ProgramRawShapeTM.Label ⊕ (RankWitnessPackTM.Label ⊕ (RankVerifierTM.Label ⊕ Control))
abbrev Register := ProgramRawShapeTM.Register ⊕ (RankWitnessPackTM.Register ⊕ (RankVerifierTM.Register ⊕ Bool))
abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Tapes := (k : Stack) → List (Alphabet k)

def shapePhase : StackPhaseLink.Phase ProgramRawShapeTM.Alphabet ProgramRawShapeTM.Label ProgramRawShapeTM.Register
    Alphabet Label Register where
  slot := .inl
  alphabet _ := rfl
  load := Sum.elim id (fun _ => .inl {})
  save := .inl
  label := .inl
  stop := .inr (.inr (.inr .pack))

def packSlot : RankWitnessPackTM.Stack → Stack
  | .instanceBits => .inl (.inl .output)
  | .output => .inr (.inr .witness)
  | k => .inr (.inl k)

def packPhase : StackPhaseLink.Phase RankWitnessPackTM.Alphabet RankWitnessPackTM.Label RankWitnessPackTM.Register
    Alphabet Label Register where
  slot := packSlot
  alphabet k := by cases k <;> rfl
  load := Sum.elim (fun _ => none) (Sum.elim id (fun _ => none))
  save x := .inr (.inl x)
  label l := .inr (.inl l)
  stop := .inr (.inr (.inr .verify))

def verifyPhase : StackPhaseLink.Phase RankVerifierTM.Alphabet RankVerifierTM.Label RankVerifierTM.Register
    Alphabet Label Register where
  slot k := .inr (.inr k)
  alphabet _ := rfl
  load := Sum.elim (fun _ => .bit none) (Sum.elim (fun _ => .bit none) (Sum.elim id (fun _ => .bit none)))
  save v := .inr (.inr (.inl v))
  label l := .inr (.inr (.inl l))
  stop := .inr (.inr (.inr .finish))

def accepted : Register → Bool
  | .inr (.inr (.inr b)) => b
  | _ => false

def finish (b : Bool) : Code := .load (fun _ => .inr (.inr (.inr b))) .halt

def shapeOkay : ProgramRawShapeTM.Register → Bool
  | .inl _ => true
  | _ => false

def instructions : Label → Code
  | .inl l => StackPhaseLink.code shapePhase (ProgramRawShapeTM.instructions l)
  | .inr (.inl l) => StackPhaseLink.code packPhase (RankWitnessPackTM.instructions l)
  | .inr (.inr (.inl l)) => StackPhaseLink.code verifyPhase (RankVerifierTM.instructions l)
  | .inr (.inr (.inr .pack)) => .branch (fun r => shapeOkay (shapePhase.load r))
      (.load (fun _ => packPhase.save none) (.goto fun _ => packPhase.label .scan)) (finish false)
  | .inr (.inr (.inr .verify)) => .load (fun _ => verifyPhase.save (.bit none)) (.goto fun _ => verifyPhase.label .readSize)
  | .inr (.inr (.inr .finish)) =>
    .branch (fun r => RankVerifierTM.accepted ⟨none,verifyPhase.load r,fun _ => []⟩) (finish true) (finish false)

def machine : FinTM2 where
  K := Stack
  k₀ := .inl (.inl .source)
  k₁ := .inr (.inr .answer)
  Γ := Alphabet
  Λ := Label
  main := .inl (.inl .queries)
  σ := Register
  initialState := .inl (.inl {})
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

def frame (witness : List Bool) : Tapes
  | .inr (.inr .witness) => witness
  | _ => []

noncomputable def start (raw witness : List Bool) : Cfg :=
  StackPhaseLink.image shapePhase (frame witness) (initList ProgramRawShapeTM.machine raw)

def timeBound (raw shape witness : Nat) : Nat := ProgramRawShapeTM.timeBound raw+RankWitnessPackTM.timeBound shape+
  RankVerifierTM.timeBound shape witness+3

end NPOracle.SATProgramShapeVerifierTM
