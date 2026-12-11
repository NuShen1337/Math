import Theoretical.Machines.SAT.SATProgramShapeVerifierTMModel
import Theoretical.Machines.SAT.SATProgramRawSignsArchiveModel
import Theoretical.Machines.SAT.SATProgramCertifyRowsTMModel

namespace NPOracle.SATProgramRankVerifierTM

open Turing SATQueryCertificate

noncomputable section

inductive Control where
  | beginShape | afterShape | beginSigns | afterSigns | afterRows
  deriving DecidableEq

instance : Fintype Control := Fintype.ofList [.beginShape,.afterShape,.beginSigns,.afterSigns,.afterRows]
  (by intro k; cases k <;> simp)

abbrev CopyAlphabet (_ : Bool) := Bool
def copySlots := [false,true]

abbrev Stack (G : Generator) := StackSnapshotTM.Stack Bool ⊕
  (SATProgramShapeVerifierTM.Stack ⊕ (SATProgramRawSignsTM.Stack G ⊕ SATProgramCertifyRowsTM.Stack G))
abbrev Alphabet (G : Generator) : Stack G → Type
  | .inl k => StackSnapshotTM.Alphabet CopyAlphabet k
  | .inr (.inl k) => SATProgramShapeVerifierTM.Alphabet k
  | .inr (.inr (.inl k)) => SATProgramRawSignsTM.Alphabet G k
  | .inr (.inr (.inr k)) => SATProgramCertifyRowsTM.Alphabet G k
abbrev Label (G : Generator) := (Bool × StackSnapshotTM.Label copySlots) ⊕
  (SATProgramShapeVerifierTM.Label ⊕ (SATProgramRawSignsTM.Label G ⊕ (SATProgramCertifyRowsTM.Label G ⊕ Control)))
abbrev Register (G : Generator) := StackSnapshotTM.Register CopyAlphabet ⊕
  (SATProgramShapeVerifierTM.Register ⊕ (SATProgramRawSignsTM.Register G ⊕ (SATProgramCertifyRowsTM.Register G ⊕ Bool)))
abbrev Cfg (G : Generator) := TM2.Cfg (Alphabet G) (Label G) (Register G)
abbrev Code (G : Generator) := TM2.Stmt (Alphabet G) (Label G) (Register G)
abbrev Tapes (G : Generator) := (k : Stack G) → List (Alphabet G k)

instance (G : Generator) : DecidableEq (Stack G) := by
  letI : DecidableEq (SATProgramRawSignsTM.Stack G) := (SATProgramRawSignsTM.machine G).kDecidableEq
  letI : DecidableEq (SATProgramCertifyRowsTM.Stack G) := (SATProgramCertifyRowsTM.machine G).kDecidableEq
  exact inferInstanceAs (DecidableEq (StackSnapshotTM.Stack Bool ⊕
    (SATProgramShapeVerifierTM.Stack ⊕ (SATProgramRawSignsTM.Stack G ⊕ SATProgramCertifyRowsTM.Stack G))))

def control (G : Generator) (l : Control) : Label G := .inr (.inr (.inr (.inr l)))

def copySlot (G : Generator) (signs : Bool) : StackSnapshotTM.Stack Bool → Stack G
  | .target false => if signs then .inr (.inr (.inl (SATProgramRawSignsTM.input G))) else .inr (.inl (.inl (.inl .source)))
  | .target true => if signs then .inr (.inr (.inr (.inr .witness))) else .inr (.inl (.inr (.inr .witness)))
  | a => .inl a

def copyPhase (G : Generator) (signs : Bool) : StackPhaseLink.Phase (StackSnapshotTM.Alphabet CopyAlphabet)
    (StackSnapshotTM.Label copySlots) (StackSnapshotTM.Register CopyAlphabet) (Alphabet G) (Label G) (Register G) where
  slot := copySlot G signs
  alphabet k := by cases signs <;> cases k <;> first | rfl | rename_i b; cases b <;> rfl
  load := Sum.elim id (fun _ => none)
  save := .inl
  label l := .inl (signs,l)
  stop := control G (if signs then .beginSigns else .beginShape)

def shapePhase (G : Generator) : StackPhaseLink.Phase SATProgramShapeVerifierTM.Alphabet SATProgramShapeVerifierTM.Label
    SATProgramShapeVerifierTM.Register (Alphabet G) (Label G) (Register G) where
  slot := fun k => .inr (.inl k)
  alphabet _ := rfl
  load := Sum.elim (fun _ => SATProgramShapeVerifierTM.machine.initialState)
    (Sum.elim id (fun _ => SATProgramShapeVerifierTM.machine.initialState))
  save r := .inr (.inl r)
  label l := .inr (.inl l)
  stop := control G .afterShape

def signsPhase (G : Generator) : StackPhaseLink.Phase (SATProgramRawSignsTM.Alphabet G) (SATProgramRawSignsTM.Label G)
    (SATProgramRawSignsTM.Register G) (Alphabet G) (Label G) (Register G) where
  slot := fun k => .inr (.inr (.inl k))
  alphabet _ := rfl
  load := Sum.elim (fun _ => .inl {}) (Sum.elim (fun _ => .inl {}) (Sum.elim id (fun _ => .inl {})))
  save r := .inr (.inr (.inl r))
  label l := .inr (.inr (.inl l))
  stop := control G .afterSigns

def rowSlot (G : Generator) : SATProgramCertifyRowsTM.Stack G → Stack G
  | .inl (.inl (.inl (.source .source))) => .inr (.inr (.inl (SATProgramRawSignsTM.input G)))
  | .inr .width => .inr (.inr (.inl (SATProgramRawSignsTM.restoredWidth G)))
  | k => .inr (.inr (.inr k))

def rowsPhase (G : Generator) : StackPhaseLink.Phase (SATProgramCertifyRowsTM.Alphabet G) (SATProgramCertifyRowsTM.Label G)
    (SATProgramCertifyRowsTM.Register G) (Alphabet G) (Label G) (Register G) where
  slot := rowSlot G
  alphabet k := by
    rcases k with ((k|k)|k)
    · rcases k with (k|k)
      · cases k with
        | source j => cases j <;> rfl
        | _ => rfl
      · rfl
    · rfl
    · cases k <;> rfl
  load := Sum.elim (fun _ => .inr none) (Sum.elim (fun _ => .inr none) (Sum.elim (fun _ => .inr none) (Sum.elim id (fun _ => .inr none))))
  save r := .inr (.inr (.inr (.inl r)))
  label l := .inr (.inr (.inr (.inl l)))
  stop := control G .afterRows

def finish (G : Generator) (b : Bool) : Code G := .load (fun _ => .inr (.inr (.inr (.inr b)))) .halt
def verdict {G : Generator} : Register G → Bool
  | .inr (.inr (.inr (.inr b))) => b
  | _ => false

def instructions (G : Generator) : Label G → Code G
  | .inl (b,l) => StackPhaseLink.code (copyPhase G b) (StackSnapshotTM.instructions copySlots l)
  | .inr (.inl l) => StackPhaseLink.code (shapePhase G) (SATProgramShapeVerifierTM.instructions l)
  | .inr (.inr (.inl l)) => StackPhaseLink.code (signsPhase G) (SATProgramRawSignsTM.instructions G l)
  | .inr (.inr (.inr (.inl l))) => StackPhaseLink.code (rowsPhase G) (SATProgramCertifyRowsTM.instructions G l)
  | .inr (.inr (.inr (.inr .beginShape))) => .load (fun _ => (shapePhase G).save SATProgramShapeVerifierTM.machine.initialState)
      (.goto fun _ => (shapePhase G).label SATProgramShapeVerifierTM.machine.main)
  | .inr (.inr (.inr (.inr .afterShape))) => .branch (fun r => SATProgramShapeVerifierTM.accepted ((shapePhase G).load r))
      (.load (fun _ => .inl none) (.goto fun _ => .inl (true,(0,false)))) (finish G false)
  | .inr (.inr (.inr (.inr .beginSigns))) => .load (fun _ => (signsPhase G).save (.inl {}))
      (.goto fun _ => (signsPhase G).label (.inl (false,.queries)))
  | .inr (.inr (.inr (.inr .afterSigns))) => .branch (fun r => (SATProgramRawSignsTM.verdict ((signsPhase G).load r)).getD false)
      (.load (fun _ => (rowsPhase G).save (.inr none)) (.goto fun _ => (rowsPhase G).label (.inr .next))) (finish G false)
  | .inr (.inr (.inr (.inr .afterRows))) => .branch (fun r => (SATProgramCertifyRowsTM.verdict ((rowsPhase G).load r)).getD false)
      (finish G true) (finish G false)

def machine (G : Generator) : FinTM2 :=
  letI : Fintype (SATProgramRawSignsTM.Stack G) := (SATProgramRawSignsTM.machine G).kFin
  letI : Fintype (SATProgramRawSignsTM.Label G) := (SATProgramRawSignsTM.machine G).ΛFin
  letI : Fintype (SATProgramRawSignsTM.Register G) := (SATProgramRawSignsTM.machine G).σFin
  letI : Fintype (SATProgramCertifyRowsTM.Stack G) := (SATProgramCertifyRowsTM.machine G).kFin
  letI : Fintype (SATProgramCertifyRowsTM.Label G) := (SATProgramCertifyRowsTM.machine G).ΛFin
  letI : Fintype (SATProgramCertifyRowsTM.Register G) := (SATProgramCertifyRowsTM.machine G).σFin
  { K := Stack G, k₀ := .inl (.source false), k₁ := .inl (.source false), Γ := Alphabet G, Λ := Label G,
    main := .inl (false,(0,false)), σ := Register G, initialState := .inl none, Γk₀Fin := inferInstanceAs (Fintype Bool),
    m := instructions G }

def saved (G : Generator) (raw witness : List Bool) : Tapes G
  | .inl (.source false) => raw
  | .inl (.source true) => witness
  | _ => []

def start (G : Generator) (raw witness : List Bool) : Cfg G :=
  ⟨some (.inl (false,(0,false))),.inl none,saved G raw witness⟩

end

end NPOracle.SATProgramRankVerifierTM
