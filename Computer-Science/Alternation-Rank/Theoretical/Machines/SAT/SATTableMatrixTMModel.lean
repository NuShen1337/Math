import Theoretical.Machines.SAT.SATMatrixCopyTMModel
import Theoretical.Machines.SAT.SATSelectBundleTMModel

namespace NPOracle.SATTableMatrixTM

open Turing SATQueryCertificate AdaptiveSATBlocks

noncomputable section

abbrev Core (G R : Generator) := SATMatrixCopyTM.machine G R
abbrev Stack (G R : Generator) := SATMatrixCopyTM.Stack G R ⊕ SATSelectBundleTM.Stack
abbrev Label (G R : Generator) := SATSelectBundleTM.Label ⊕ (SATMatrixCopyTM.Label G R ⊕ Bool)
abbrev Register (G R : Generator) := SATSelectBundleTM.Register ⊕ SATMatrixCopyTM.Register G R
abbrev Alphabet (G R : Generator) : Stack G R → Type
  | .inl k => SATMatrixCopyTM.Alphabet G R k
  | .inr k => SATSelectBundleTM.Alphabet k

abbrev Cfg (G R : Generator) := TM2.Cfg (Alphabet G R) (Label G R) (Register G R)
abbrev Code (G R : Generator) := TM2.Stmt (Alphabet G R) (Label G R) (Register G R)
abbrev Tapes (G R : Generator) := ∀ k : Stack G R, List (Alphabet G R k)
abbrev answerTape (G R : Generator) : Stack G R := .inl (SATMatrixCopyTM.answerTape G R)

abbrev coinsPort (G R : Generator) : SATMatrixCopyTM.Stack G R :=
  .inl (.inl (.inl (SATMatrixCopyTM.reportSlot R .coins)))
abbrev tracePort (G R : Generator) : SATMatrixCopyTM.Stack G R :=
  .inl (.inl (.inl (SATMatrixCopyTM.reportSlot R .answers)))
abbrev yesPort (G R : Generator) : SATMatrixCopyTM.Stack G R :=
  .inl (.inl (.inr (.inl (.inl (.inl (.inr (.inl .witnesses)))))))

def route (G R : Generator) : SATSelectBundleTM.Stack → Stack G R
  | .inr (some .output) => .inl (coinsPort G R)
  | .inl (.trace,.output) => .inl (tracePort G R)
  | .inl (.yes,.output) => .inl (yesPort G R)
  | k => .inr k

def selectPhase (G R : Generator) : StackPhaseLink.Phase SATSelectBundleTM.Alphabet
    SATSelectBundleTM.Label SATSelectBundleTM.Register (Alphabet G R) (Label G R) (Register G R) where
  slot := route G R
  alphabet k := by
    rcases k with (⟨p,k⟩ | _ | u)
    · cases p <;> cases k <;> rfl
    · rfl
    · cases u <;> rfl
  label := .inl
  stop := .inr (.inr false)
  load := Sum.elim id (fun _ => .inl none)
  save := .inl

def corePhase (G R : Generator) : StackPhaseLink.Phase (SATMatrixCopyTM.Alphabet G R)
    (SATMatrixCopyTM.Label G R) (SATMatrixCopyTM.Register G R) (Alphabet G R) (Label G R) (Register G R) where
  slot := .inl
  alphabet _ := rfl
  label l := .inr (.inl l)
  stop := .inr (.inr true)
  load := Sum.elim (fun _ => .inl none) id
  save := .inr

def instructions (G R : Generator) : Label G R → Code G R
  | .inl l => StackPhaseLink.code (selectPhase G R) (SATSelectBundleTM.instructions l)
  | .inr (.inl l) => StackPhaseLink.code (corePhase G R) (SATMatrixCopyTM.instructions G R l)
  | .inr (.inr false) => .load (fun _ => .inr (Core G R).initialState)
      (.goto fun _ => .inr (.inl (Core G R).main))
  | .inr (.inr true) => .load (fun _ => .inl (.inl none)) .halt

def machine (G R : Generator) : FinTM2 :=
  letI : Fintype (SATMatrixCopyTM.Stack G R) := (Core G R).kFin
  letI : Fintype (SATMatrixCopyTM.Label G R) := (Core G R).ΛFin
  letI : Fintype (SATMatrixCopyTM.Register G R) := (Core G R).σFin
  { K := Stack G R, Γ := Alphabet G R, Λ := Label G R, σ := Register G R,
    k₀ := .inl (Core G R).k₀, k₁ := answerTape G R,
    main := .inl (.inl .scan), initialState := .inl (.inl none),
    Γk₀Fin := inferInstanceAs (Fintype Bool), m := instructions G R }

def saved (G R : Generator) (s : Layout) (word mask candidate : List Bool) : Tapes G R
  | .inl k => (SATMatrixCopyTM.start G R s word [] [] [] mask candidate).stk k
  | .inr _ => []

/-- All table entries are present at entry, with one copy of the choice bits. -/
def start (G R : Generator) (s : Layout)
    (word first random traces witnesses choice mask candidate : List Bool) : Cfg G R :=
  StackPhaseLink.image (selectPhase G R) (saved G R s word mask candidate)
    (SATSelectBundleTM.start choice random ⟨first,traces,witnesses,s.tapeSize,s.slots,s.slots * s.witness⟩)

open Polynomial in
def timeBound (G R : Generator) (coins calls : Polynomial Nat) : Polynomial Nat :=
  let copies := C 2 * (coins + C 100)
  let width := G.queryClock.comp (C 4 * X + C 2 * coins + calls + C 3)
  let tape := copies * coins
  let slots := copies * calls
  let shifts := tape + C 1
  C 2 * (shifts + C 1) + shifts * (C 2 * tape + C 3) + C 1 +
    shifts * (C 2 * slots + C 3) + C 1 + shifts * (C 2 * (slots * width) + C 3) + C 1 +
    C 2 * (tape + C 1) + C 1 + C 1 + SATMatrixCopyTM.timeBound G R coins calls + C 1

end

end NPOracle.SATTableMatrixTM
