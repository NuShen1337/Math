import Theoretical.Machines.SAT.SATTraceCursorTMModel
import Theoretical.Machines.SAT.SATWitnessOccurrenceTMModel

namespace NPOracle.SATClaimStepTM

open Turing SATQueryCertificate

noncomputable section

abbrev Stack (G : Generator) := SATWitnessOccurrenceTM.Stack G ⊕ (SATTraceCursorTM.Stack ⊕ Unit)
abbrev Label (G : Generator) := SATTraceCursorTM.Label ⊕ (SATWitnessOccurrenceTM.Label G ⊕ Bool)
abbrev Register (G : Generator) := SATTraceCursorTM.Register ⊕ (SATWitnessOccurrenceTM.Register G ⊕ Bool)

instance (G : Generator) : DecidableEq (Stack G) :=
  letI : DecidableEq (SATWitnessOccurrenceTM.Stack G) := (SATWitnessOccurrenceTM.machine G).kDecidableEq
  inferInstanceAs (DecidableEq (SATWitnessOccurrenceTM.Stack G ⊕ (SATTraceCursorTM.Stack ⊕ Unit)))

abbrev Alphabet (G : Generator) : Stack G → Type
  | .inl k => SATWitnessOccurrenceTM.Alphabet G k
  | .inr (.inl k) => SATTraceCursorTM.Alphabet k
  | .inr (.inr _) => Bool

abbrev Cfg (G : Generator) := TM2.Cfg (Alphabet G) (Label G) (Register G)
abbrev Code (G : Generator) := TM2.Stmt (Alphabet G) (Label G) (Register G)
abbrev Tapes (G : Generator) := ∀ k : Stack G, List (Alphabet G k)

abbrev wordTape (G : Generator) : SATWitnessOccurrenceTM.Stack G := .inl (SATWitnessOccurrenceTM.generatorInput G)
abbrev coinTape (G : Generator) : SATWitnessOccurrenceTM.Stack G := .inr (.inl .right)
abbrev historyTape (G : Generator) : SATWitnessOccurrenceTM.Stack G := .inr (.inr ())
abbrev witnessTape (G : Generator) : SATWitnessOccurrenceTM.Stack G := .inl (SATWitnessOccurrenceTM.candidateTape G)
abbrev answerTape (G : Generator) : Stack G := .inl (.inl (.inr ()))
abbrev savedClaim (G : Generator) : Stack G := .inr (.inr ())

def cursorSlot (G : Generator) : SATTraceCursorTM.Stack → Stack G
  | .history => .inl (historyTape G)
  | .candidate => .inl (witnessTape G)
  | k => .inr (.inl k)

def cursorPhase (G : Generator) : StackPhaseLink.Phase SATTraceCursorTM.Alphabet SATTraceCursorTM.Label
    SATTraceCursorTM.Register (Alphabet G) (Label G) (Register G) where
  slot := cursorSlot G
  alphabet k := by cases k <;> rfl
  load := Sum.elim id (fun _ => {})
  save := .inl
  label := .inl
  stop := .inr (.inr false)

def checkPhase (G : Generator) : StackPhaseLink.Phase (SATWitnessOccurrenceTM.Alphabet G) (SATWitnessOccurrenceTM.Label G)
    (SATWitnessOccurrenceTM.Register G) (Alphabet G) (Label G) (Register G) where
  slot := .inl
  alphabet _ := rfl
  load := Sum.elim (fun _ => (SATWitnessOccurrenceTM.machine G).initialState) (Sum.elim id (fun _ => (SATWitnessOccurrenceTM.machine G).initialState))
  save r := .inr (.inl r)
  label l := .inr (.inl l)
  stop := .inr (.inr true)

def boolRegister {G : Generator} : Register G → Bool := Sum.elim (fun _ => false) (Sum.elim (fun _ => false) id)

def instructions (G : Generator) : Label G → Code G
  | .inl l => StackPhaseLink.code (cursorPhase G) (SATTraceCursorTM.instructions l)
  | .inr (.inl l) => StackPhaseLink.code (checkPhase G) (SATWitnessOccurrenceTM.instructions G l)
  | .inr (.inr false) => .push (savedClaim G) (fun r => ((cursorPhase G).load r).claim.getD false)
      (.load (fun _ => (checkPhase G).save (SATWitnessOccurrenceTM.machine G).initialState)
        (.goto fun _ => (checkPhase G).label (SATWitnessOccurrenceTM.machine G).main))
  | .inr (.inr true) => .pop (answerTape G) (fun _ b => .inr (.inr (!(b.getD false))))
      (.pop (savedClaim G) (fun r b => .inr (.inr (b.getD false && boolRegister r)))
        (.push (answerTape G) boolRegister (.load (fun _ => .inr (.inr false)) .halt)))

def machine (G : Generator) : FinTM2 :=
  letI : Fintype (SATWitnessOccurrenceTM.Stack G) := (SATWitnessOccurrenceTM.machine G).kFin
  letI : Fintype (SATWitnessOccurrenceTM.Label G) := (SATWitnessOccurrenceTM.machine G).ΛFin
  letI : Fintype (SATWitnessOccurrenceTM.Register G) := (SATWitnessOccurrenceTM.machine G).σFin
  { K := Stack G, Γ := Alphabet G, Λ := Label G, σ := Register G,
    k₀ := .inr (.inl .trace), k₁ := answerTape G, main := .inl .claim, initialState := .inl {},
    Γk₀Fin := inferInstanceAs (Fintype Bool), m := instructions G }

def work (G : Generator) (word tape : List Bool) : Tapes G
  | .inl k => (SATWitnessOccurrenceTM.start G word tape [] []).stk k
  | .inr _ => []

def start (G : Generator) (word tape trace witnesses before : List Bool) (width : Nat) : Cfg G :=
  StackPhaseLink.image (cursorPhase G) (work G word tape) (SATTraceCursorTM.start trace witnesses before width)

def endTapes (G : Generator) (traceTail witnessTail before : List Bool) (width : Nat) (bad : Bool) : Tapes G
  | .inl (.inl (.inr _)) => [bad]
  | .inr (.inl .trace) => traceTail
  | .inr (.inl .witnesses) => witnessTail
  | .inr (.inl .before) => before.reverse
  | .inr (.inl .width) => List.replicate width ()
  | _ => []

def final (G : Generator) (traceTail witnessTail before : List Bool) (width : Nat) (bad : Bool) : Cfg G :=
  ⟨none, .inr (.inr false), endTapes G traceTail witnessTail before width bad⟩

def timeBound (G : Generator) (word tape history width : Nat) : Nat :=
  SATTraceCursorTM.timeBound history width + SATWitnessOccurrenceTM.timeBound G word tape history width + 2

end

end NPOracle.SATClaimStepTM
