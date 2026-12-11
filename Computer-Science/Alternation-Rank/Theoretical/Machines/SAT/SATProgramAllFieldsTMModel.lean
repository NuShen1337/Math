import Theoretical.Machines.Core.ProgramSignRowTMModel
import Theoretical.Machines.SAT.SATProgramFieldMonotoneTMModel
import Theoretical.Machines.Core.StackSnapshotTMModel
import Theoretical.Machines.Core.StackClearTMModel
import Theoretical.Machines.Core.StackRunSizeModel

namespace NPOracle.SATProgramAllFieldsTM

open Turing SATQueryCertificate

noncomputable section

inductive Control where
  | next | afterRow | afterCopy | afterField | advance
  deriving DecidableEq

instance : Fintype Control := Fintype.ofList [.next,.afterRow,.afterCopy,.afterField,.advance]
  (by intro k; cases k <;> simp)

abbrev LocalStack (G : Generator) := SATProgramFieldMonotoneTM.Stack G
abbrev LocalAlphabet (G : Generator) := SATProgramFieldMonotoneTM.Alphabet G

def workSlots (G : Generator) : List (LocalStack G) :=
  letI : Fintype (LocalStack G) := (SATProgramFieldMonotoneTM.machine G).kFin
  Finset.univ.toList

abbrev CopyAlphabet (_ : Unit) := Bool
def copySlots : List Unit := [()]

abbrev Stack (G : Generator) := (ProgramSignRowTM.Stack ⊕ Bool) ⊕ LocalStack G
abbrev Alphabet (G : Generator) : Stack G → Type
  | .inl (.inl k) => ProgramSignRowTM.Alphabet k
  | .inl (.inr _) => Bool
  | .inr k => LocalAlphabet G k
abbrev Label (G : Generator) := ProgramSignRowTM.Label ⊕ (StackSnapshotTM.Label copySlots ⊕
  (SATProgramFieldMonotoneTM.Label G ⊕ (StackClearTM.Label (workSlots G) ⊕ Control)))
abbrev Register (G : Generator) := ProgramSignRowTM.Register ⊕ (StackSnapshotTM.Register CopyAlphabet ⊕
  (SATProgramFieldMonotoneTM.Register G ⊕ (Bool ⊕ Option Bool)))
abbrev Cfg (G : Generator) := TM2.Cfg (Alphabet G) (Label G) (Register G)
abbrev Code (G : Generator) := TM2.Stmt (Alphabet G) (Label G) (Register G)
abbrev Bank (G : Generator) := (k : Stack G) → List (Alphabet G k)

instance (G : Generator) : DecidableEq (Stack G) :=
  letI : DecidableEq (LocalStack G) := (SATProgramFieldMonotoneTM.machine G).kDecidableEq
  inferInstanceAs (DecidableEq ((ProgramSignRowTM.Stack ⊕ Bool) ⊕ LocalStack G))

def archive (G : Generator) : Stack G := .inl (.inr false)
def rowPlane (G : Generator) (negative : Bool) : Stack G := .inl (.inl (.plane negative))
def arityCounter (G : Generator) (arity : Bool) : Stack G := .inl (.inl (.counter arity))
def localSource (G : Generator) : LocalStack G := .inl (.inr (.inl (.source .source)))
def localIndex (G : Generator) : LocalStack G := .inl (.inr (.inl (.source .index)))
def localSign (G : Generator) (negative : Bool) : LocalStack G :=
  .inl (.inl (false, if negative then .negative else .positive))
def localHistory (G : Generator) (right : Bool) : LocalStack G :=
  .inl (.inl (false, if right then .right else .left))

def rowSlot (G : Generator) : ProgramSignRowTM.Stack → Stack G
  | .row b => .inr (localSign G b)
  | .history b => .inr (localHistory G b)
  | .index => .inr (localIndex G)
  | k => .inl (.inl k)

def control (G : Generator) (l : Control) : Label G := .inr (.inr (.inr (.inr l)))

def rowPhase (G : Generator) : StackPhaseLink.Phase ProgramSignRowTM.Alphabet ProgramSignRowTM.Label
    ProgramSignRowTM.Register (Alphabet G) (Label G) (Register G) where
  slot := rowSlot G
  alphabet k := by cases k <;> rfl
  load := Sum.elim id (fun _ => {})
  save := .inl
  label := .inl
  stop := control G .afterRow

def copySlot (G : Generator) : StackSnapshotTM.Stack Unit → Stack G
  | .source _ => archive G
  | .scratch _ => .inl (.inr true)
  | .target _ => .inr (localSource G)

def copyPhase (G : Generator) : StackPhaseLink.Phase (StackSnapshotTM.Alphabet CopyAlphabet)
    (StackSnapshotTM.Label copySlots) (StackSnapshotTM.Register CopyAlphabet) (Alphabet G) (Label G) (Register G) where
  slot := copySlot G
  alphabet k := by cases k <;> rfl
  load := Sum.elim (fun _ => none) (Sum.elim id (fun _ => none))
  save r := .inr (.inl r)
  label l := .inr (.inl l)
  stop := control G .afterCopy

def fieldPhase (G : Generator) : StackPhaseLink.Phase (LocalAlphabet G) (SATProgramFieldMonotoneTM.Label G)
    (SATProgramFieldMonotoneTM.Register G) (Alphabet G) (Label G) (Register G) where
  slot := .inr
  alphabet _ := rfl
  load := Sum.elim (fun _ => .inl (.inl {})) (Sum.elim (fun _ => .inl (.inl {}))
    (Sum.elim id (fun _ => .inl (.inl {}))))
  save r := .inr (.inr (.inl r))
  label l := .inr (.inr (.inl l))
  stop := control G .afterField

def clearPhase (G : Generator) : StackPhaseLink.Phase (LocalAlphabet G) (StackClearTM.Label (workSlots G))
    Bool (Alphabet G) (Label G) (Register G) where
  slot := .inr
  alphabet _ := rfl
  load := Sum.elim (fun _ => false) (Sum.elim (fun _ => false) (Sum.elim (fun _ => false) (Sum.elim id (fun _ => false))))
  save r := .inr (.inr (.inr (.inl r)))
  label l := .inr (.inr (.inr (.inl l)))
  stop := control G .advance

def result (G : Generator) (b : Option Bool) : Register G := .inr (.inr (.inr (.inr b)))
def readResult {G : Generator} : Register G → Option Bool
  | .inr (.inr (.inr (.inr b))) => b
  | _ => none

def finish (G : Generator) (b : Bool) : Code G := .load (fun _ => result G (some b)) .halt

def instructions (G : Generator) : Label G → Code G
  | .inl l => StackPhaseLink.code (rowPhase G) (ProgramSignRowTM.instructions l)
  | .inr (.inl l) => StackPhaseLink.code (copyPhase G) (StackSnapshotTM.instructions copySlots l)
  | .inr (.inr (.inl l)) => StackPhaseLink.code (fieldPhase G) (SATProgramFieldMonotoneTM.instructions G l)
  | .inr (.inr (.inr (.inl l))) => StackPhaseLink.code (clearPhase G) (StackClearTM.instructions (workSlots G) l)
  | .inr (.inr (.inr (.inr .next))) =>
    .peek (arityCounter G false) (fun _ u => result G (some u.isSome))
      (.branch (fun r => (readResult r).getD false)
        (.load (fun _ => .inl {}) (.goto fun _ => .inl (.scan true))) (finish G true))
  | .inr (.inr (.inr (.inr .afterRow))) => .branch (fun r => ((rowPhase G).load r).okay)
      (.load (fun _ => .inr (.inl none)) (.goto fun _ => .inr (.inl (0,false)))) (finish G false)
  | .inr (.inr (.inr (.inr .afterCopy))) =>
    .load (fun _ => (fieldPhase G).save (.inl (.inl {}))) (.goto fun _ => (fieldPhase G).label (.inl (.inl .scan)))
  | .inr (.inr (.inr (.inr .afterField))) =>
    .branch (fun r => (Sum.elim (fun _ => none) id ((fieldPhase G).load r)).getD false)
      (.load (fun _ => (clearPhase G).save false) (.goto fun _ => (clearPhase G).label 0)) (finish G false)
  | .inr (.inr (.inr (.inr .advance))) =>
    .pop (arityCounter G false) (fun _ _ => result G none)
      (.push (arityCounter G true) (fun _ => ()) (.goto fun _ => control G .next))

def machine (G : Generator) : FinTM2 :=
  letI : Fintype (LocalStack G) := (SATProgramFieldMonotoneTM.machine G).kFin
  letI : Fintype (SATProgramFieldMonotoneTM.Label G) := (SATProgramFieldMonotoneTM.machine G).ΛFin
  letI : Fintype (SATProgramFieldMonotoneTM.Register G) := (SATProgramFieldMonotoneTM.machine G).σFin
  { K := Stack G
    k₀ := archive G
    k₁ := archive G
    Γ := Alphabet G
    Λ := Label G
    main := control G .next
    σ := Register G
    initialState := result G none
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := instructions G }

def bank (G : Generator) (raw pos neg : List Bool) (i remaining : Nat) : Bank G
  | .inl (.inr false) => raw
  | .inl (.inl (.plane false)) => pos
  | .inl (.inl (.plane true)) => neg
  | .inl (.inl (.counter true)) => List.replicate i ()
  | .inl (.inl (.counter false)) => List.replicate remaining ()
  | _ => []

def ready (G : Generator) (raw pos neg : List Bool) (i remaining : Nat) : Cfg G :=
  ⟨some (control G .next),result G none,bank G raw pos neg i remaining⟩

def start (G : Generator) (raw pos neg : List Bool) (n : Nat) : Cfg G := ready G raw pos neg 0 n

def done (G : Generator) (s : Bank G) (b : Bool) : Cfg G := ⟨none,result G (some b),s⟩

def roundClock (G : Generator) (L field : Nat) : Nat :=
  4*L + field + (workSlots G).length *
    (L + field * StackRunSize.machineBound (SATProgramFieldMonotoneTM.machine G) + 1) + 15

end

end NPOracle.SATProgramAllFieldsTM
