import Theoretical.Machines.SAT.SATProgramAllFieldsResultModel

namespace NPOracle.SATProgramRawSignsTM

open Turing SATQueryCertificate

noncomputable section

inductive Control where
  | afterHeader | split | afterSplit | afterFields
  deriving DecidableEq

instance : Fintype Control := Fintype.ofList [.afterHeader,.split,.afterSplit,.afterFields]
  (by intro k; cases k <;> simp)

def copySlots : List Unit := [()]
abbrev WidthAlphabet (_ : Unit) := Unit

abbrev Stack (G : Generator) := SATProgramAllFieldsTM.Stack G ⊕ RankHeaderTM.Stack
abbrev Alphabet (G : Generator) : Stack G → Type
  | .inl k => SATProgramAllFieldsTM.Alphabet G k
  | .inr k => RankHeaderTM.Alphabet k
abbrev Label (G : Generator) := (Bool × RankHeaderTM.Label) ⊕ (StackSnapshotTM.Label copySlots ⊕
  (SATProgramAllFieldsTM.Label G ⊕ Control))
abbrev Register (G : Generator) := RankHeaderTM.Register ⊕ (StackSnapshotTM.Register WidthAlphabet ⊕
  (SATProgramAllFieldsTM.Register G ⊕ Option Bool))
abbrev Cfg (G : Generator) := TM2.Cfg (Alphabet G) (Label G) (Register G)
abbrev Code (G : Generator) := TM2.Stmt (Alphabet G) (Label G) (Register G)
abbrev Tapes (G : Generator) := (k : Stack G) → List (Alphabet G k)

instance (G : Generator) : DecidableEq (Stack G) :=
  letI : DecidableEq (SATProgramAllFieldsTM.Stack G) := (SATProgramAllFieldsTM.machine G).kDecidableEq
  inferInstanceAs (DecidableEq (SATProgramAllFieldsTM.Stack G ⊕ RankHeaderTM.Stack))

def control (G : Generator) (l : Control) : Label G := .inr (.inr (.inr l))

def input (G : Generator) : Stack G := .inl (SATProgramAllFieldsTM.archive G)
def width (G : Generator) : Stack G := .inl (SATProgramAllFieldsTM.arityCounter G false)
def plane (G : Generator) (negative : Bool) : Stack G := .inl (SATProgramAllFieldsTM.rowPlane G negative)

def headerSlot (G : Generator) (split : Bool) : RankHeaderTM.Stack → Stack G
  | .source => if split then plane G true else input G
  | .width => width G
  | .signs => plane G (!split)
  | k => .inr k

def headerPhase (G : Generator) (split : Bool) : StackPhaseLink.Phase RankHeaderTM.Alphabet RankHeaderTM.Label
    RankHeaderTM.Register (Alphabet G) (Label G) (Register G) where
  slot := headerSlot G split
  alphabet k := by cases split <;> cases k <;> rfl
  load := Sum.elim id (fun _ => {})
  save := .inl
  label l := .inl (split,l)
  stop := control G (if split then .afterSplit else .afterHeader)

def copySlot (G : Generator) : StackSnapshotTM.Stack Unit → Stack G
  | .source _ => width G
  | .scratch _ => .inr .negativeRows
  | .target _ => .inr .positiveRows

def copyPhase (G : Generator) : StackPhaseLink.Phase (StackSnapshotTM.Alphabet WidthAlphabet)
    (StackSnapshotTM.Label copySlots) (StackSnapshotTM.Register WidthAlphabet) (Alphabet G) (Label G) (Register G) where
  slot := copySlot G
  alphabet k := by cases k <;> rfl
  load := Sum.elim (fun _ => none) (Sum.elim id (fun _ => none))
  save r := .inr (.inl r)
  label l := .inr (.inl l)
  stop := control G .split

def fieldsPhase (G : Generator) : StackPhaseLink.Phase (SATProgramAllFieldsTM.Alphabet G) (SATProgramAllFieldsTM.Label G)
    (SATProgramAllFieldsTM.Register G) (Alphabet G) (Label G) (Register G) where
  slot := .inl
  alphabet _ := rfl
  load := Sum.elim (fun _ => SATProgramAllFieldsTM.result G none) (Sum.elim (fun _ => SATProgramAllFieldsTM.result G none)
    (Sum.elim id (fun _ => SATProgramAllFieldsTM.result G none)))
  save r := .inr (.inr (.inl r))
  label l := .inr (.inr (.inl l))
  stop := control G .afterFields

def finish (G : Generator) (b : Bool) : Code G := .load (fun _ => .inr (.inr (.inr (some b)))) .halt

def verdict {G : Generator} : Register G → Option Bool
  | .inr (.inr (.inr b)) => b
  | _ => none

def instructions (G : Generator) : Label G → Code G
  | .inl (b,l) => StackPhaseLink.code (headerPhase G b) (RankHeaderTM.instructions l)
  | .inr (.inl l) => StackPhaseLink.code (copyPhase G) (StackSnapshotTM.instructions copySlots l)
  | .inr (.inr (.inl l)) => StackPhaseLink.code (fieldsPhase G) (SATProgramAllFieldsTM.instructions G l)
  | .inr (.inr (.inr .afterHeader)) => .branch (fun r => ((headerPhase G false).load r).accepted)
      (.load (fun _ => .inr (.inl none)) (.goto fun _ => .inr (.inl (0,false)))) (finish G false)
  | .inr (.inr (.inr .split)) => .load (fun _ => .inl {}) (.goto fun _ => .inl (true,.row false))
  | .inr (.inr (.inr .afterSplit)) => .branch (fun r => ((headerPhase G true).load r).accepted)
      (.load (fun _ => (fieldsPhase G).save (SATProgramAllFieldsTM.result G none))
        (.goto fun _ => (fieldsPhase G).label (SATProgramAllFieldsTM.control G .next))) (finish G false)
  | .inr (.inr (.inr .afterFields)) =>
    .branch (fun r => (SATProgramAllFieldsTM.readResult ((fieldsPhase G).load r)).getD false)
      (finish G true) (finish G false)

def machine (G : Generator) : FinTM2 :=
  letI : Fintype (SATProgramAllFieldsTM.Stack G) := (SATProgramAllFieldsTM.machine G).kFin
  letI : Fintype (SATProgramAllFieldsTM.Label G) := (SATProgramAllFieldsTM.machine G).ΛFin
  letI : Fintype (SATProgramAllFieldsTM.Register G) := (SATProgramAllFieldsTM.machine G).σFin
  { K := Stack G
    k₀ := input G
    k₁ := input G
    Γ := Alphabet G
    Λ := Label G
    main := .inl (false,.queries)
    σ := Register G
    initialState := .inl {}
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := instructions G }

def bank (G : Generator) (raw pos neg : List Bool) (n rows : Nat) : Tapes G
  | .inl k => SATProgramAllFieldsTM.bank G raw pos neg 0 n k
  | .inr .positiveRows => List.replicate rows ()
  | .inr _ => []

def headerClock (length : Nat) := 16*(length+1)^2

def timeBound (G : Generator) (length field : Nat) :=
  headerClock length + SATProgramAllFieldsTM.allClock G length length field+1

end

end NPOracle.SATProgramRawSignsTM
