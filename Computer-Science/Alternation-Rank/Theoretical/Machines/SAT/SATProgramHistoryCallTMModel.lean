import Theoretical.Machines.SAT.SATProgramFieldDecisionTMModel
import Theoretical.Machines.Core.StackSnapshotTMModel
import Theoretical.Machines.Core.StackClearTMModel
import Theoretical.Machines.Core.StackRunSizeModel

namespace NPOracle.SATProgramHistoryCallTM

open Turing SATQueryCertificate

noncomputable section

inductive Input where
  | source | index | history
  deriving DecidableEq

instance : Fintype Input := Fintype.ofList [.source,.index,.history] (by intro k; cases k <;> simp)

abbrev InputAlphabet : Input → Type
  | .index => Unit
  | _ => Bool

instance (k : Input) : Inhabited (InputAlphabet k) := by cases k <;> infer_instance
instance (k : Input) : Fintype (InputAlphabet k) := by cases k <;> infer_instance

def fields : List Input := [.source,.index,.history]

abbrev Stack (G : Generator) := StackSnapshotTM.Stack Input ⊕ (SATProgramFieldDecisionTM.Stack G ⊕ Unit)
abbrev Alphabet (G : Generator) : Stack G → Type
  | .inl k => StackSnapshotTM.Alphabet InputAlphabet k
  | .inr (.inl k) => SATProgramFieldDecisionTM.Alphabet G k
  | .inr (.inr _) => Bool

/-- Each invocation uses the same local verifier stacks. The archive holds
the raw field stream, unary field index, and history across invocations. -/
def clearSlots (G : Generator) : List (SATProgramFieldDecisionTM.Stack G) :=
  letI := G.machine.kFin
  Finset.univ.toList

abbrev Label (G : Generator) := StackSnapshotTM.Label fields ⊕
  (SATProgramFieldDecisionTM.Label G ⊕ (StackClearTM.Label (clearSlots G) ⊕ Fin 4))
abbrev Register (G : Generator) := StackSnapshotTM.Register InputAlphabet ⊕
  (SATProgramFieldDecisionTM.Register G ⊕ (Bool × Option Bool))
abbrev Cfg (G : Generator) := TM2.Cfg (Alphabet G) (Label G) (Register G)
abbrev Code (G : Generator) := TM2.Stmt (Alphabet G) (Label G) (Register G)
abbrev Tapes (G : Generator) := (k : Stack G) → List (Alphabet G k)

def frameStack : Input → SATProgramFrameTM.Stack
  | .source => .source | .index => .index | .history => .history

def solverSlot (G : Generator) : SATProgramFieldDecisionTM.Stack G → Stack G
  | .inl .source => .inl (.target .source)
  | .inl .index => .inl (.target .index)
  | .inl .history => .inl (.target .history)
  | k => .inr (.inl k)

theorem solverAlphabet (G : Generator) (k : SATProgramFieldDecisionTM.Stack G) :
    SATProgramFieldDecisionTM.Alphabet G k = Alphabet G (solverSlot G k) := by
  cases k with | inl j => cases j <;> rfl | inr j => rfl

def stage (G : Generator) (i : Fin 4) : Label G := .inr (.inr (.inr i))

def snapshotPhase (G : Generator) : StackPhaseLink.Phase (StackSnapshotTM.Alphabet InputAlphabet)
    (StackSnapshotTM.Label fields) (StackSnapshotTM.Register InputAlphabet)
    (Alphabet G) (Label G) (Register G) where
  slot := .inl
  alphabet _ := rfl
  load := Sum.elim id (fun _ => none)
  save := .inl
  label := .inl
  stop := stage G 0

def solverPhase (G : Generator) : StackPhaseLink.Phase (SATProgramFieldDecisionTM.Alphabet G)
    (SATProgramFieldDecisionTM.Label G) (SATProgramFieldDecisionTM.Register G)
    (Alphabet G) (Label G) (Register G) where
  slot := solverSlot G
  alphabet := solverAlphabet G
  load := Sum.elim (fun _ => .inl {}) (Sum.elim id (fun _ => .inl {}))
  save x := .inr (.inl x)
  label l := .inr (.inl l)
  stop := stage G 1

def clearPhase (G : Generator) : StackPhaseLink.Phase
    (SATProgramFieldDecisionTM.Alphabet G) (StackClearTM.Label (clearSlots G)) Bool
    (Alphabet G) (Label G) (Register G) where
  slot := solverSlot G
  alphabet := solverAlphabet G
  load := Sum.elim (fun _ => false) (Sum.elim (fun _ => false) Prod.fst)
  save x := .inr (.inr (x,none))
  label l := .inr (.inr (.inl l))
  stop := stage G 2

def answer (G : Generator) : Register G → Option Bool :=
  Sum.elim (fun _ => none) (Sum.elim (fun _ => none) Prod.snd)

def verdictStack (G : Generator) : Stack G := .inr (.inl (.inr (.inr .answer)))
def output (G : Generator) : Stack G := .inr (.inr ())

def instructions (G : Generator) : Label G → Code G
  | .inl l => StackPhaseLink.code (snapshotPhase G) (StackSnapshotTM.instructions fields l)
  | .inr (.inl l) => StackPhaseLink.code (solverPhase G) (SATProgramFieldDecisionTM.instructions G l)
  | .inr (.inr (.inl l)) =>
    StackPhaseLink.code (clearPhase G) (StackClearTM.instructions (clearSlots G) l)
  | .inr (.inr (.inr i)) =>
    if i = 0 then
      .load (fun _ => .inr (.inl (.inl {}))) (.goto fun _ => .inr (.inl (.inl .choose)))
    else if i = 1 then
      let clear : Code G := .load (fun _ => .inr (.inr (false,none))) (.goto fun _ => .inr (.inr (.inl 0)))
      .peek (verdictStack G) (fun _ x => .inr (.inr (false,x)))
        (.branch (fun r => (answer G r).isSome) (.push (output G) (fun r => (answer G r).getD false) clear) clear)
    else .halt

def machine (G : Generator) : FinTM2 :=
  letI := G.machine.kFin
  letI := G.machine.ΛFin
  letI := G.machine.σFin
  { K := Stack G
    k₀ := .inl (.source .source)
    k₁ := output G
    Γ := Alphabet G
    Λ := Label G
    main := .inl (0,false)
    σ := Register G
    initialState := .inl none
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := instructions G }

def bank (raw history : List Bool) (i : Nat) : StackSnapshotTM.Bank InputAlphabet
  | .source => raw | .index => List.replicate i () | .history => history

def emptyBank : StackSnapshotTM.Bank InputAlphabet := fun _ => []

def saved (G : Generator) (raw history : List Bool) (i : Nat) : Tapes G
  | .inl (.source k) => bank raw history i k
  | _ => []

def start (G : Generator) (raw history : List Bool) (i : Nat) : Cfg G :=
  ⟨some (.inl (0,false)),.inl none,saved G raw history i⟩

def final (G : Generator) (raw history : List Bool) (i : Nat) (b : Option Bool) : Cfg G :=
  let t : Tapes G := fun | .inr (.inr _) => b.toList | k => saved G raw history i k
  ⟨none,.inr (.inr (false,none)),t⟩

def callTime (G : Generator) (size solve : Nat) : Nat :=
  6*(size+1)+solve+(clearSlots G).length *
    (size+solve*StackRunSize.machineBound (SATProgramFieldDecisionTM.machine G)+1)+5

end

end NPOracle.SATProgramHistoryCallTM
