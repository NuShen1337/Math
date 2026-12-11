import Theoretical.Machines.SAT.SATBlockDecisionModel
import Theoretical.Machines.Core.UnaryScheduleTMModel
import Mathlib.Tactic.FinCases

namespace NPOracle.SATUniformMatrixTM

open Turing SATQueryCertificate AdaptiveSATBlocks Polynomial

noncomputable section

variable (G R : Generator) (coins calls : Polynomial Nat)

def sizes : Fin 11 → Polynomial Nat :=
  let copies := C 2 * (coins + C 100)
  let tape := copies * coins
  let shifts := tape + C 1
  let slots := copies * calls
  let width := G.queryClock.comp (C 4 * X + C 2 * coins + calls + C 3)
  fun
    | 0 => tape
    | 1 => shifts * slots
    | 2 => shifts
    | 3 => slots
    | 4 => tape
    | 5 => slots
    | 6 => slots * width
    | 7 => coins
    | 8 => calls
    | 9 => copies
    | _ => width

abbrev Core := SATBlockMatrixTM.machine G R
abbrev Stack := SATBlockMatrixTM.Stack G R ⊕ UnaryScheduleTM.Stack 11

instance : DecidableEq (Stack G R) :=
  letI : DecidableEq (SATBlockMatrixTM.Stack G R) := (Core G R).kDecidableEq
  inferInstanceAs (DecidableEq (SATBlockMatrixTM.Stack G R ⊕ UnaryScheduleTM.Stack 11))

abbrev Label := UnaryScheduleTM.Label (sizes G coins calls) ⊕ (SATBlockMatrixTM.Label G R ⊕ Bool)
abbrev Register := Option Bool ⊕ SATBlockMatrixTM.Register G R
abbrev Alphabet : Stack G R → Type
  | .inl k => SATBlockMatrixTM.Alphabet G R k
  | .inr k => UnaryScheduleTM.Alphabet k

abbrev Cfg := TM2.Cfg (Alphabet G R) (Label G R coins calls) (Register G R)
abbrev Code := TM2.Stmt (Alphabet G R) (Label G R coins calls) (Register G R)
abbrev Tapes := ∀ k : Stack G R, List (Alphabet G R k)
abbrev answerTape : Stack G R := .inl (SATBlockMatrixTM.answerTape G R)

abbrev report (f : SATMatrixCopyTM.Field) : SATBlockMatrixTM.Stack G R :=
  .inl (.inl (.inl (.inl (.inl (SATMatrixCopyTM.reportSlot R f)))))

abbrev verifierWidth : SATBlockMatrixTM.Stack G R :=
  .inl (.inl (.inl (.inl (.inr (.inl (.inl (.inl (.inr (.inl .width)))))))))

def counter : Fin 11 → SATBlockMatrixTM.Stack G R
  | 0 => .inr (.random,.width)
  | 1 => .inr (.traces,.width)
  | 2 => .inr (.choice,.width)
  | 3 => .inr (.mask,.width)
  | 4 => .inl (.inr (.inl (.shift,.width)))
  | 5 => .inl (.inr (.inl (.trace,.width)))
  | 6 => .inl (.inr (.inl (.yes,.width)))
  | 7 => report G R .coinWidth
  | 8 => report G R .calls
  | 9 => report G R .copies
  | _ => verifierWidth G R

def route : UnaryScheduleTM.Stack 11 → Stack G R
  | .inl false => .inl (report G R .word)
  | .inr (.inr i) => .inl (counter G R i)
  | k => .inr k

def preparePhase : StackPhaseLink.Phase (UnaryScheduleTM.Alphabet (n := 11))
    (UnaryScheduleTM.Label (sizes G coins calls)) (Option Bool)
    (Alphabet G R) (Label G R coins calls) (Register G R) where
  slot := route G R
  alphabet k := by
    rcases k with (b | (k | i))
    · cases b <;> rfl
    · rfl
    · fin_cases i <;> rfl
  label := .inl
  stop := .inr (.inr false)
  load := Sum.elim id (fun _ => none)
  save := .inl

def corePhase : StackPhaseLink.Phase (SATBlockMatrixTM.Alphabet G R)
    (SATBlockMatrixTM.Label G R) (SATBlockMatrixTM.Register G R)
    (Alphabet G R) (Label G R coins calls) (Register G R) where
  slot := .inl
  alphabet _ := rfl
  label l := .inr (.inl l)
  stop := .inr (.inr true)
  load := Sum.elim (fun _ => .inl {}) id
  save := .inr

def instructions : Label G R coins calls → Code G R coins calls
  | .inl l => StackPhaseLink.code (preparePhase G R coins calls) (UnaryScheduleTM.instructions (sizes G coins calls) l)
  | .inr (.inl l) => StackPhaseLink.code (corePhase G R coins calls) (SATBlockMatrixTM.instructions G R l)
  | .inr (.inr false) => .load (fun _ => .inr (Core G R).initialState)
      (.goto fun _ => .inr (.inl (Core G R).main))
  | .inr (.inr true) => .load (fun _ => .inl none) .halt

def machine : FinTM2 :=
  letI : Fintype (SATBlockMatrixTM.Stack G R) := (Core G R).kFin
  letI : Fintype (SATBlockMatrixTM.Label G R) := (Core G R).ΛFin
  letI : Fintype (SATBlockMatrixTM.Register G R) := (Core G R).σFin
  { K := Stack G R, Γ := Alphabet G R, Λ := Label G R coins calls, σ := Register G R,
    k₀ := .inl (report G R .word), k₁ := answerTape G R,
    main := .inl (.inl false), initialState := .inl none,
    Γk₀Fin := inferInstanceAs (Fintype Bool), m := instructions G R coins calls }

def seed (first second third : List Bool) : Tapes G R
  | .inl (.inl (.inr (.inl (.shift,.source)))) => first
  | .inl (.inl (.inr (.inl (.yes,.source)))) => second
  | .inl (.inl (.inl (.inl (.inr (.inl (.inl (.inl (.inl (.inr (.inl .witness)))))))))) => third
  | _ => []

/-- The initial tapes contain only the word and the three quantified strings. -/
def start (word first second third : List Bool) : Cfg G R coins calls :=
  StackPhaseLink.image (preparePhase G R coins calls) (seed G R first second third)
    (initList (UnaryScheduleTM.machine (sizes G coins calls)) word)

def timeBound := UnaryScheduleTM.timeBound (sizes G coins calls) + C 1 +
  SATBlockMatrixTM.timeBound G R coins calls + C 1

open StateTransition in
def returns (word first second third : List Bool) (bit : Bool) : Prop :=
  ∃ c : Cfg G R coins calls, Nonempty (EvalsToInTime (machine G R coins calls).step
    (start G R coins calls word first second third)
    (some c) ((timeBound G R coins calls).eval word.length)) ∧ c.l = none ∧ c.stk (answerTape G R) = [bit]

end

end NPOracle.SATUniformMatrixTM
