import Theoretical.Machines.SAT.SATProgramFrameTMModel
import Theoretical.Machines.SAT.SATGeneratedDecisionTMModel

namespace NPOracle.SATProgramFieldDecisionTM

open Turing SATQueryCertificate

noncomputable section

abbrev Stack (G : Generator) := SATProgramFrameTM.Stack ⊕ SATGeneratedDecisionTM.Stack G
abbrev Label (G : Generator) := SATProgramFrameTM.Label ⊕ (SATGeneratedDecisionTM.Label G ⊕ Bool)
abbrev Register (G : Generator) := SATProgramFrameTM.Register ⊕ SATGeneratedDecisionTM.Register G

abbrev Alphabet (G : Generator) : Stack G → Type
  | .inl k => SATProgramFrameTM.Alphabet k
  | .inr k => SATGeneratedDecisionTM.Alphabet G k

abbrev Cfg (G : Generator) := TM2.Cfg (Alphabet G) (Label G) (Register G)
abbrev Code (G : Generator) := TM2.Stmt (Alphabet G) (Label G) (Register G)
abbrev Tapes (G : Generator) := ∀ k : Stack G, List (Alphabet G k)

def handoff (G : Generator) : Label G := .inr (.inr false)
def finish (G : Generator) : Label G := .inr (.inr true)

def framePhase (G : Generator) : StackPhaseLink.Phase SATProgramFrameTM.Alphabet SATProgramFrameTM.Label
    SATProgramFrameTM.Register (Alphabet G) (Label G) (Register G) where
  slot := .inl
  alphabet _ := rfl
  load := Sum.elim id (fun _ => {})
  save := .inl
  label := .inl
  stop := handoff G

def decisionInput (G : Generator) : SATGeneratedDecisionTM.Stack G := .inl G.machine.k₀

def decideSlot (G : Generator) (k : SATGeneratedDecisionTM.Stack G) : Stack G :=
  letI := G.machine.kDecidableEq
  if k = decisionInput G then .inl .output else .inr k

def decidePhase (G : Generator) :
    StackPhaseLink.Phase (SATGeneratedDecisionTM.Alphabet G) (SATGeneratedDecisionTM.Label G)
      (SATGeneratedDecisionTM.Register G) (Alphabet G) (Label G) (Register G) where
  slot := decideSlot G
  alphabet k := by
    by_cases h : k = decisionInput G
    · subst k
      rw [decideSlot,ite_eq_left rfl]
      exact G.inputBool
    · rw [decideSlot,ite_eq_right h]
  load := Sum.elim (fun _ => (SATGeneratedDecisionTM.machine G).initialState) id
  save := .inr
  label := fun l => .inr (.inl l)
  stop := finish G

def instructions (G : Generator) : Label G → Code G
  | .inl l => StackPhaseLink.code (framePhase G) (SATProgramFrameTM.instructions l)
  | .inr (.inl l) => StackPhaseLink.code (decidePhase G) (SATGeneratedDecisionTM.instructions G l)
  | .inr (.inr false) => .branch (fun r => ((framePhase G).load r).okay)
    (.load (fun _ => .inr (SATGeneratedDecisionTM.machine G).initialState)
      (.goto fun _ => .inr (.inl (SATGeneratedDecisionTM.machine G).main))) .halt
  | .inr (.inr true) => .halt

def machine (G : Generator) : FinTM2 :=
  letI := G.machine.kFin
  letI := G.machine.ΛFin
  letI := G.machine.σFin
  {
    K := Stack G
    k₀ := .inl .source
    k₁ := .inr (.inr .answer)
    Γ := Alphabet G
    Λ := Label G
    main := .inl .choose
    σ := Register G
    initialState := .inl {}
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := instructions G
  }

def blank (G : Generator) : Tapes G := fun _ => []

def start (G : Generator) (fields history : List Bool) (i : Nat) : Cfg G :=
  StackPhaseLink.image (framePhase G) (blank G) (SATProgramFrameTM.start fields history i)

end

end NPOracle.SATProgramFieldDecisionTM
