import Theoretical.Machines.SAT.SATExhaustiveTMModel
import Theoretical.Machines.SAT.SATQueryCertificateModel

namespace NPOracle.SATGeneratedDecisionTM

open Turing SATQueryCertificate

noncomputable section

abbrev Stack (G : Generator) := G.machine.K ⊕ SATExhaustiveTM.Stack
abbrev Label (G : Generator) := G.machine.Λ ⊕ (SATExhaustiveTM.Label ⊕ Bool)
abbrev Register (G : Generator) := G.machine.σ ⊕ SATExhaustiveTM.Register

abbrev Alphabet (G : Generator) : Stack G → Type
  | .inl k => G.machine.Γ k
  | .inr k => SATExhaustiveTM.Alphabet k

abbrev Cfg (G : Generator) := TM2.Cfg (Alphabet G) (Label G) (Register G)
abbrev Code (G : Generator) := TM2.Stmt (Alphabet G) (Label G) (Register G)
abbrev Tapes (G : Generator) := ∀ k : Stack G, List (Alphabet G k)

def handoff (G : Generator) : Label G := .inr (.inr false)
def finish (G : Generator) : Label G := .inr (.inr true)

def generatePhase (G : Generator) : StackPhaseLink.Phase G.machine.Γ G.machine.Λ G.machine.σ
    (Alphabet G) (Label G) (Register G) where
  slot := .inl
  alphabet _ := rfl
  load := Sum.elim id (fun _ => G.machine.initialState)
  save := .inl
  label := .inl
  stop := handoff G

def decisionSlot (G : Generator) : SATExhaustiveTM.Stack → Stack G
  | .archive false => .inl G.machine.k₁
  | k => .inr k

def decisionPhase (G : Generator) :
    StackPhaseLink.Phase SATExhaustiveTM.Alphabet SATExhaustiveTM.Label SATExhaustiveTM.Register
      (Alphabet G) (Label G) (Register G) where
  slot := decisionSlot G
  alphabet k := by
    cases k with
    | archive b => cases b with | false => exact G.outputBool.symm | true => rfl
    | _ => rfl
  load := Sum.elim (fun _ => SATExhaustiveTM.machine.initialState) id
  save := .inr
  label := fun l => .inr (.inl l)
  stop := finish G

def instructions (G : Generator) : Label G → Code G
  | .inl l => StackPhaseLink.code (generatePhase G) (G.machine.m l)
  | .inr (.inl l) => StackPhaseLink.code (decisionPhase G) (SATExhaustiveTM.instructions l)
  | .inr (.inr false) => .load (fun _ => .inr SATExhaustiveTM.machine.initialState)
      (.goto fun _ => .inr (.inl SATExhaustiveTM.machine.main))
  | .inr (.inr true) => .peek (.inr .answer) (fun _ b => .inr (.control b)) .halt

def machine (G : Generator) : FinTM2 :=
  letI := G.machine.kFin
  letI := G.machine.ΛFin
  letI := G.machine.σFin
  {
    K := Stack G
    k₀ := .inl G.machine.k₀
    k₁ := .inr .answer
    Γ := Alphabet G
    Λ := Label G
    main := .inl G.machine.main
    σ := Register G
    initialState := .inl G.machine.initialState
    Γk₀Fin := G.machine.Γk₀Fin
    m := instructions G
  }

def inputBits (G : Generator) (bits : List Bool) : List ((machine G).Γ (machine G).k₀) :=
  cast (congrArg List G.inputBool.symm) bits

end

end NPOracle.SATGeneratedDecisionTM
