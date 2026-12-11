import Theoretical.Machines.SAT.SATClaimStepTMModel
import Theoretical.Machines.Core.StackSnapshotTMModel
import Theoretical.Hierarchy.Advice.AdaptiveSATOccurrenceTimeModel

namespace NPOracle.SATClaimRowTM

open Turing SATQueryCertificate

noncomputable section

/-- The flag in each control label records whether a previous positive
claim has already failed. It survives both nested machine runs. -/
inductive Control where
  | next (bad : Bool) | enter (bad : Bool) | collect (bad : Bool)
  deriving DecidableEq, Fintype

def slots : List Bool := [false, true]
abbrev Bits (_ : Bool) := Bool
abbrev Stack (G : Generator) := SATClaimStepTM.Stack G ⊕ (Bool × Bool)
abbrev Label (G : Generator) := (Bool × StackSnapshotTM.Label slots) ⊕ ((Bool × SATClaimStepTM.Label G) ⊕ Control)
abbrev Register (G : Generator) := StackSnapshotTM.Register Bits ⊕ (SATClaimStepTM.Register G ⊕ Bool)

instance (G : Generator) : DecidableEq (Stack G) :=
  letI : DecidableEq (SATClaimStepTM.Stack G) := (SATClaimStepTM.machine G).kDecidableEq
  inferInstanceAs (DecidableEq (SATClaimStepTM.Stack G ⊕ (Bool × Bool)))

abbrev Alphabet (G : Generator) : Stack G → Type
  | .inl k => SATClaimStepTM.Alphabet G k
  | .inr _ => Bool

abbrev Cfg (G : Generator) := TM2.Cfg (Alphabet G) (Label G) (Register G)
abbrev Code (G : Generator) := TM2.Stmt (Alphabet G) (Label G) (Register G)
abbrev Tapes (G : Generator) := ∀ k : Stack G, List (Alphabet G k)
abbrev traceTape (G : Generator) : Stack G := .inl (.inr (.inl .trace))
abbrev answerTape (G : Generator) : Stack G := .inl (SATClaimStepTM.answerTape G)

def copySlot (G : Generator) : StackSnapshotTM.Stack Bool → Stack G
  | .source k => .inr (false, k)
  | .scratch k => .inr (true, k)
  | .target false => .inl (.inl (SATClaimStepTM.wordTape G))
  | .target true => .inl (.inl (SATClaimStepTM.coinTape G))

def copyPhase (G : Generator) (bad : Bool) : StackPhaseLink.Phase (StackSnapshotTM.Alphabet Bits)
    (StackSnapshotTM.Label slots) (StackSnapshotTM.Register Bits) (Alphabet G) (Label G) (Register G) where
  slot := copySlot G
  alphabet k := by cases k with
    | source _ | scratch _ => rfl
    | target k => cases k <;> first | rfl | exact G.inputBool.symm
  load := Sum.elim id (fun _ => none)
  save := .inl
  label l := .inl (bad, l)
  stop := .inr (.inr (.enter bad))

def claimPhase (G : Generator) (bad : Bool) : StackPhaseLink.Phase (SATClaimStepTM.Alphabet G)
    (SATClaimStepTM.Label G) (SATClaimStepTM.Register G) (Alphabet G) (Label G) (Register G) where
  slot := .inl
  alphabet _ := rfl
  load := Sum.elim (fun _ => (SATClaimStepTM.machine G).initialState)
    (Sum.elim id (fun _ => (SATClaimStepTM.machine G).initialState))
  save r := .inr (.inl r)
  label l := .inr (.inl (bad, l))
  stop := .inr (.inr (.collect bad))

def flag {G : Generator} : Register G → Bool := Sum.elim (fun _ => false) (Sum.elim (fun _ => false) id)

def instructions (G : Generator) : Label G → Code G
  | .inl (bad, l) => StackPhaseLink.code (copyPhase G bad) (StackSnapshotTM.instructions slots l)
  | .inr (.inl (bad, l)) => StackPhaseLink.code (claimPhase G bad) (SATClaimStepTM.instructions G l)
  | .inr (.inr (.next bad)) => .peek (traceTape G) (fun _ b => .inr (.inr b.isSome))
      (.branch flag
        (.load (fun _ => .inl none) (.goto fun _ => .inl (bad, 0, false)))
        (.push (answerTape G) (fun _ => bad) (.load (fun _ => .inl none) .halt)))
  | .inr (.inr (.enter bad)) =>
      .load (fun _ => (claimPhase G bad).save (SATClaimStepTM.machine G).initialState)
        (.goto fun _ => (claimPhase G bad).label (SATClaimStepTM.machine G).main)
  | .inr (.inr (.collect bad)) => .pop (answerTape G) (fun _ b => .inr (.inr (bad || b.getD false)))
      (.goto fun r => .inr (.inr (.next (flag r))))

def machine (G : Generator) : FinTM2 :=
  letI : Fintype (SATClaimStepTM.Stack G) := (SATClaimStepTM.machine G).kFin
  letI : Fintype (SATClaimStepTM.Label G) := (SATClaimStepTM.machine G).ΛFin
  letI : Fintype (SATClaimStepTM.Register G) := (SATClaimStepTM.machine G).σFin
  { K := Stack G, Γ := Alphabet G, Λ := Label G, σ := Register G,
    k₀ := traceTape G, k₁ := answerTape G, main := .inr (.inr (.next false)), initialState := .inr (.inr false),
    Γk₀Fin := inferInstanceAs (Fintype Bool), m := instructions G }

def source (word tape : List Bool) : StackSnapshotTM.Bank Bits
  | false => word
  | true => tape

def bank (G : Generator) (word tape trace witnesses before : List Bool) (width : Nat) (result : List Bool) : Tapes G
  | .inl (.inl (.inl (.inr _))) => result
  | .inl (.inr (.inl .trace)) => trace
  | .inl (.inr (.inl .witnesses)) => witnesses
  | .inl (.inr (.inl .before)) => before.reverse
  | .inl (.inr (.inl .width)) => List.replicate width ()
  | .inr (false, k) => source word tape k
  | _ => []

def ready (G : Generator) (word tape trace witnesses before : List Bool) (width : Nat) (bad : Bool) : Cfg G :=
  ⟨some (.inr (.inr (.next bad))), .inr (.inr bad), bank G word tape trace witnesses before width []⟩

def start (G : Generator) (word tape trace witnesses : List Bool) (width : Nat) : Cfg G :=
  ready G word tape trace witnesses [] width false

def final (G : Generator) (word tape trace rest : List Bool) (width : Nat) (bad : Bool) : Cfg G :=
  ⟨none, .inl none, bank G word tape [] rest trace width [bad]⟩

def copyTime (word tape : Nat) := 2 * (2 * (word + tape + 1)) + 1
def stepTime (G : Generator) (word tape calls width : Nat) :=
  copyTime word tape + SATClaimStepTM.timeBound G word tape calls width + 3
def timeBound (G : Generator) (word tape calls width : Nat) := calls * stepTime G word tape calls width + 1

open Polynomial AdaptiveSATBlocks in
def rowTime (G : Generator) (coins calls : Polynomial Nat) : Polynomial Nat :=
  let width := G.queryClock.comp (C 4 * X + C 2 * coins + calls + C 3)
  let copy := C 4 * (X + coins + C 1) + C 1
  calls * (copy + (C 2 * calls + C 2 * width + C 5 + occurrenceTime G coins calls + C 2) + C 3) + C 1

end

end NPOracle.SATClaimRowTM
