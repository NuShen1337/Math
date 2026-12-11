import Theoretical.Machines.SAT.SATTableMatrixTMModel

namespace NPOracle.SATBlockMatrixTM

open Turing SATQueryCertificate AdaptiveSATBlocks

noncomputable section

inductive Field where
  | random | traces | witnesses | choice | mask | candidate
  deriving DecidableEq

inductive Cut where
  | random | traces | choice | mask
  deriving DecidableEq

instance : Fintype Cut := Fintype.ofList [.random,.traces,.choice,.mask] (by intro k; cases k <;> simp)

abbrev Fields := Field → List Bool
abbrev Widths := Cut → Nat

def source : Cut → Field
  | .random | .traces => .witnesses
  | .choice | .mask => .candidate

def target : Cut → Field
  | .random => .random
  | .traces => .traces
  | .choice => .choice
  | .mask => .mask

def widths (s : Layout) : Widths
  | .random => s.tapeSize
  | .traces => s.shifts * s.slots
  | .choice => s.shifts
  | .mask => s.slots

def raw (second third : List Bool) : Fields
  | .witnesses => second
  | .candidate => third
  | _ => []

abbrev Core (G R : Generator) := SATTableMatrixTM.machine G R
abbrev Stack (G R : Generator) := SATTableMatrixTM.Stack G R ⊕ (Cut × FixedBlockSelectTM.Stack)
abbrev Label (G R : Generator) := (Cut × FixedBlockSelectTM.Label) ⊕ (SATTableMatrixTM.Label G R ⊕ Option Cut)
abbrev Register (G R : Generator) := FixedBlockSelectTM.Register ⊕ SATTableMatrixTM.Register G R
abbrev Alphabet (G R : Generator) : Stack G R → Type
  | .inl k => SATTableMatrixTM.Alphabet G R k
  | .inr (_,k) => FixedBlockSelectTM.Alphabet k

abbrev Cfg (G R : Generator) := TM2.Cfg (Alphabet G R) (Label G R) (Register G R)
abbrev Code (G R : Generator) := TM2.Stmt (Alphabet G R) (Label G R) (Register G R)
abbrev Tapes (G R : Generator) := ∀ k : Stack G R, List (Alphabet G R k)
abbrev answerTape (G R : Generator) : Stack G R := .inl (SATTableMatrixTM.answerTape G R)

def port (G R : Generator) : Field → SATTableMatrixTM.Stack G R
  | .random => .inr (.inr (some .tape))
  | .traces => .inr (.inl (.trace,.source))
  | .witnesses => .inr (.inl (.yes,.source))
  | .choice => .inr (.inr none)
  | .mask => .inl (.inl (.inr (.inl (.inr (.inr ())))))
  | .candidate => .inl (.inl (.inr (.inl (.inl (SATClaimStepTM.witnessTape G)))))

theorem binary (G R : Generator) (f : Field) : SATTableMatrixTM.Alphabet G R (port G R f) = Bool := by
  cases f <;> rfl

def route (G R : Generator) (p : Cut) : FixedBlockSelectTM.Stack → Stack G R
  | .source => .inl (port G R (source p))
  | .output => .inl (port G R (target p))
  | k => .inr (p,k)

def readPhase (G R : Generator) (p : Cut) : StackPhaseLink.Phase FixedBlockSelectTM.Alphabet
    FixedBlockSelectTM.Label FixedBlockSelectTM.Register (Alphabet G R) (Label G R) (Register G R) where
  slot := route G R p
  alphabet k := by cases k <;> cases p <;> rfl
  label l := .inl (p,l)
  stop := .inr (.inr (some p))
  load := Sum.elim id (fun _ => {})
  save := .inl

def corePhase (G R : Generator) : StackPhaseLink.Phase (SATTableMatrixTM.Alphabet G R)
    (SATTableMatrixTM.Label G R) (SATTableMatrixTM.Register G R) (Alphabet G R) (Label G R) (Register G R) where
  slot := .inl
  alphabet _ := rfl
  label l := .inr (.inl l)
  stop := .inr (.inr none)
  load := Sum.elim (fun _ => .inl (.inl none)) id
  save := .inr

def nextCut (G R : Generator) (p : Cut) : Code G R :=
  .load (fun _ => .inl {}) (.goto fun _ => .inl (p,.choose))

def instructions (G R : Generator) : Label G R → Code G R
  | .inl (p,l) => StackPhaseLink.code (readPhase G R p) (FixedBlockSelectTM.instructions l)
  | .inr (.inl l) => StackPhaseLink.code (corePhase G R) (SATTableMatrixTM.instructions G R l)
  | .inr (.inr (some .random)) => nextCut G R .traces
  | .inr (.inr (some .traces)) => nextCut G R .choice
  | .inr (.inr (some .choice)) => nextCut G R .mask
  | .inr (.inr (some .mask)) => .load (fun _ => .inr (Core G R).initialState)
      (.goto fun _ => .inr (.inl (Core G R).main))
  | .inr (.inr none) => .load (fun _ => .inl {}) .halt

def machine (G R : Generator) : FinTM2 :=
  letI : Fintype (SATTableMatrixTM.Stack G R) := (Core G R).kFin
  letI : Fintype (SATTableMatrixTM.Label G R) := (Core G R).ΛFin
  letI : Fintype (SATTableMatrixTM.Register G R) := (Core G R).σFin
  { K := Stack G R, Γ := Alphabet G R, Λ := Label G R, σ := Register G R,
    k₀ := .inl (Core G R).k₀, k₁ := answerTape G R,
    main := .inl (.random,.choose), initialState := .inl {},
    Γk₀Fin := inferInstanceAs (Fintype Bool), m := instructions G R }

def table (G R : Generator) (s : Layout) (word first : List Bool) (x : Fields) :=
  SATTableMatrixTM.start G R s word first (x .random) (x .traces) (x .witnesses) (x .choice) (x .mask) (x .candidate)

def bank (G R : Generator) (s : Layout) (word first : List Bool) (x : Fields) (n : Widths) : Tapes G R
  | .inl k => (table G R s word first x).stk k
  | .inr (p,.width) => List.replicate (n p) ()
  | _ => []

def ready (G R : Generator) (s : Layout) (word first : List Bool) (p : Cut) (x : Fields) (n : Widths) : Cfg G R :=
  ⟨some (.inl (p,.choose)),.inl {},bank G R s word first x n⟩

def start (G R : Generator) (s : Layout) (word first second third : List Bool) : Cfg G R :=
  ready G R s word first .random (raw second third) (widths s)

open Polynomial in
def timeBound (G R : Generator) (coins calls : Polynomial Nat) : Polynomial Nat :=
  let copies := C 2 * (coins + C 100)
  let tape := copies * coins
  let slots := copies * calls
  let shifts := tape + C 1
  C 2 * (tape + shifts * slots + shifts + slots) + C 17 + SATTableMatrixTM.timeBound G R coins calls

end

end NPOracle.SATBlockMatrixTM
