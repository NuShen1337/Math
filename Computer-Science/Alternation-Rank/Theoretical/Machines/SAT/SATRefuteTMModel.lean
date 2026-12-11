import Theoretical.Machines.SAT.SATRefuteLocateTMModel
import Theoretical.Machines.SAT.SATClaimStepTMModel
import Theoretical.Hierarchy.Advice.AdaptiveSATOccurrenceTimeModel
import Theoretical.Machines.Core.FirstSetBitTMModel

namespace NPOracle.SATRefuteTM

open Turing SATQueryCertificate

noncomputable section

abbrev Stack (G : Generator) := SATWitnessOccurrenceTM.Stack G ⊕ (SATRefuteLocateTM.Stack ⊕ Unit)
abbrev Label (G : Generator) := FirstSetBitTM.Label ⊕ (SATRefuteLocateTM.Label ⊕
  (SATWitnessOccurrenceTM.Label G ⊕ Option Bool))
abbrev Register (G : Generator) := Option Bool ⊕ SATWitnessOccurrenceTM.Register G

instance (G : Generator) : DecidableEq (Stack G) :=
  letI : DecidableEq (SATWitnessOccurrenceTM.Stack G) := (SATWitnessOccurrenceTM.machine G).kDecidableEq
  inferInstanceAs (DecidableEq (SATWitnessOccurrenceTM.Stack G ⊕ (SATRefuteLocateTM.Stack ⊕ Unit)))

abbrev Alphabet (G : Generator) : Stack G → Type
  | .inl k => SATWitnessOccurrenceTM.Alphabet G k
  | .inr (.inl k) => SATRefuteLocateTM.Alphabet k
  | .inr (.inr _) => Bool

abbrev Cfg (G : Generator) := TM2.Cfg (Alphabet G) (Label G) (Register G)
abbrev Code (G : Generator) := TM2.Stmt (Alphabet G) (Label G) (Register G)
abbrev Tapes (G : Generator) := ∀ k : Stack G, List (Alphabet G k)
abbrev answerTape (G : Generator) : Stack G := .inl (.inl (.inr ()))

def maskPhase (G : Generator) : StackPhaseLink.Phase FirstSetBitTM.Alphabet FirstSetBitTM.Label
    (Option Bool) (Alphabet G) (Label G) (Register G) where
  slot := fun | false => .inr (.inr ()) | true => .inr (.inl .index)
  alphabet k := by cases k <;> rfl
  load := Sum.elim id (fun _ => none)
  save := .inl
  label := .inl
  stop := .inr (.inr (.inr none))

def locateSlot (G : Generator) : SATRefuteLocateTM.Stack → Stack G
  | .random => .inl (SATClaimStepTM.coinTape G)
  | .history => .inl (SATClaimStepTM.historyTape G)
  | k => .inr (.inl k)

def locatePhase (G : Generator) : StackPhaseLink.Phase SATRefuteLocateTM.Alphabet SATRefuteLocateTM.Label
    (Option Bool) (Alphabet G) (Label G) (Register G) where
  slot := locateSlot G
  alphabet k := by cases k <;> rfl
  load := Sum.elim id (fun _ => none)
  save := .inl
  label l := .inr (.inl l)
  stop := .inr (.inr (.inr (some false)))

def verifyPhase (G : Generator) : StackPhaseLink.Phase (SATWitnessOccurrenceTM.Alphabet G)
    (SATWitnessOccurrenceTM.Label G) (SATWitnessOccurrenceTM.Register G) (Alphabet G) (Label G) (Register G) where
  slot := .inl
  alphabet _ := rfl
  load := Sum.elim (fun _ => (SATWitnessOccurrenceTM.machine G).initialState) id
  save := .inr
  label l := .inr (.inr (.inl l))
  stop := .inr (.inr (.inr (some true)))

def reject (G : Generator) : Code G := .push (answerTape G) (fun _ => false) (.load (fun _ => .inl none) .halt)

def instructions (G : Generator) : Label G → Code G
  | .inl l => StackPhaseLink.code (maskPhase G) (FirstSetBitTM.instructions l)
  | .inr (.inl l) => StackPhaseLink.code (locatePhase G) (SATRefuteLocateTM.instructions l)
  | .inr (.inr (.inl l)) => StackPhaseLink.code (verifyPhase G) (SATWitnessOccurrenceTM.instructions G l)
  | .inr (.inr (.inr none)) => .branch (fun r => (maskPhase G).load r == some true)
      (.load (fun _ => .inl none) (.goto fun _ => .inr (.inl .locate))) (reject G)
  | .inr (.inr (.inr (some false))) => .branch (fun r => (locatePhase G).load r == some false)
      (.load (fun _ => .inr (SATWitnessOccurrenceTM.machine G).initialState)
        (.goto fun _ => (verifyPhase G).label (SATWitnessOccurrenceTM.machine G).main)) (reject G)
  | .inr (.inr (.inr (some true))) => .load (fun _ => .inl none) .halt

def machine (G : Generator) : FinTM2 :=
  letI : Fintype (SATWitnessOccurrenceTM.Stack G) := (SATWitnessOccurrenceTM.machine G).kFin
  letI : Fintype (SATWitnessOccurrenceTM.Label G) := (SATWitnessOccurrenceTM.machine G).ΛFin
  letI : Fintype (SATWitnessOccurrenceTM.Register G) := (SATWitnessOccurrenceTM.machine G).σFin
  { K := Stack G, Γ := Alphabet G, Λ := Label G, σ := Register G,
    k₀ := .inr (.inr ()), k₁ := answerTape G, main := .inl .scan, initialState := .inl none,
    Γk₀Fin := inferInstanceAs (Fintype Bool), m := instructions G }

def source (G : Generator) (word coins answers candidate : List Bool) (coinWidth calls : Nat) : Tapes G
  | .inl k => (SATWitnessOccurrenceTM.start G word [] [] candidate).stk k
  | .inr (.inl k) => (SATRefuteLocateTM.start coins answers coinWidth calls 0).stk k
  | .inr (.inr _) => []

def start (G : Generator) (word coins answers mask candidate : List Bool) (coinWidth calls : Nat) : Cfg G :=
  StackPhaseLink.image (maskPhase G) (source G word coins answers candidate coinWidth calls) (FirstSetBitTM.start mask)

open Polynomial AdaptiveSATBlocks in
def refuteTime (G : Generator) (coins calls : Polynomial Nat) : Polynomial Nat :=
  let copies := C 2 * (coins + C 100)
  C 2 * (copies * calls + C 1) + copies * (C 2 * coins + C 2 * calls + C 4) +
    occurrenceTime G coins calls + C 3

end

end NPOracle.SATRefuteTM
