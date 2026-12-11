import Theoretical.Machines.SAT.SATReportFrameTMModel
import Theoretical.Hierarchy.Advice.UnframedMajorityTMModel
import Theoretical.Hierarchy.Advice.AdaptiveSATBlocksModel
import Theoretical.Machines.Core.StackPhaseLink

namespace NPOracle.SATReportTM

open Turing SATQueryCertificate

noncomputable section

abbrev Stack (R : Generator) := R.machine.K ⊕ (SATReportFrameTM.Stack ⊕ (UnframedMajorityTM.Stack ⊕ Unit))
abbrev Label (R : Generator) := SATReportFrameTM.Label ⊕ (R.machine.Λ ⊕ (UnframedMajorityTM.Label ⊕ (Bool × Bool)))
abbrev Register (R : Generator) := Option Bool ⊕ (R.machine.σ ⊕ UnframedMajorityTM.Register)

instance (R : Generator) : DecidableEq (Stack R) :=
  letI : DecidableEq R.machine.K := R.machine.kDecidableEq
  inferInstanceAs (DecidableEq (R.machine.K ⊕ (SATReportFrameTM.Stack ⊕ (UnframedMajorityTM.Stack ⊕ Unit))))

abbrev Alphabet (R : Generator) : Stack R → Type
  | .inl k => R.machine.Γ k
  | .inr (.inl k) => SATReportFrameTM.Alphabet k
  | .inr (.inr (.inl _)) => Bool
  | .inr (.inr (.inr _)) => Unit

abbrev Cfg (R : Generator) := TM2.Cfg (Alphabet R) (Label R) (Register R)
abbrev Code (R : Generator) := TM2.Stmt (Alphabet R) (Label R) (Register R)
abbrev Tapes (R : Generator) := ∀ k : Stack R, List (Alphabet R k)
abbrev copiesTape (R : Generator) : Stack R := .inr (.inr (.inr ()))
abbrev votesTape (R : Generator) : Stack R := .inr (.inr (.inl .input))
abbrev answerTape (R : Generator) : Stack R := .inr (.inr (.inl .answer))

def frameSlot (R : Generator) : SATReportFrameTM.Stack → Stack R
  | .code => .inl R.machine.k₀
  | k => .inr (.inl k)

def framePhase (R : Generator) : StackPhaseLink.Phase SATReportFrameTM.Alphabet SATReportFrameTM.Label (Option Bool)
    (Alphabet R) (Label R) (Register R) where
  slot := frameSlot R
  alphabet k := by cases k <;> first | rfl | exact R.inputBool.symm
  load := Sum.elim id (fun _ => none)
  save := .inl
  label := .inl
  stop := .inr (.inr (.inr (false,true)))

def outputPhase (R : Generator) : StackPhaseLink.Phase R.machine.Γ R.machine.Λ R.machine.σ
    (Alphabet R) (Label R) (Register R) where
  slot := .inl
  alphabet _ := rfl
  load := Sum.elim (fun _ => R.machine.initialState) (Sum.elim id (fun _ => R.machine.initialState))
  save r := .inr (.inl r)
  label l := .inr (.inl l)
  stop := .inr (.inr (.inr (true,false)))

def majorityPhase (R : Generator) : StackPhaseLink.Phase UnframedMajorityTM.Alphabet UnframedMajorityTM.Label
    UnframedMajorityTM.Register (Alphabet R) (Label R) (Register R) where
  slot k := .inr (.inr (.inl k))
  alphabet _ := rfl
  load := Sum.elim (fun _ => (false,none)) (Sum.elim (fun _ => (false,none)) id)
  save r := .inr (.inr r)
  label l := .inr (.inr (.inl l))
  stop := .inr (.inr (.inr (true,true)))

abbrev next (R : Generator) : Label R := .inr (.inr (.inr (false,false)))

def instructions (R : Generator) : Label R → Code R
  | .inl l => StackPhaseLink.code (framePhase R) (SATReportFrameTM.instructions l)
  | .inr (.inl l) => StackPhaseLink.code (outputPhase R) (R.machine.m l)
  | .inr (.inr (.inl l)) => StackPhaseLink.code (majorityPhase R) (UnframedMajorityTM.instructions l)
  | .inr (.inr (.inr (false,false))) => .pop (copiesTape R) (fun _ u => .inl (some u.isSome))
      (.branch (fun r => (framePhase R).load r == some true)
        (.load (fun _ => .inl none) (.goto fun _ => .inl .readTrace))
        (.load (fun _ => .inr (.inr (false,none))) (.goto fun _ => .inr (.inr (.inl .scan)))))
  | .inr (.inr (.inr (false,true))) => .load (fun _ => .inr (.inl R.machine.initialState))
      (.goto fun _ => .inr (.inl R.machine.main))
  | .inr (.inr (.inr (true,false))) =>
      .pop (.inl R.machine.k₁) (fun _ b => .inl (b.map (cast R.outputBool)))
        (.push (votesTape R) (fun r => ((framePhase R).load r).getD false)
          (.load (fun _ => .inl none) (.goto fun _ => next R)))
  | .inr (.inr (.inr (true,true))) => .load (fun _ => .inl none) .halt

def machine (R : Generator) : FinTM2 :=
  letI : Fintype R.machine.K := R.machine.kFin
  letI : Fintype R.machine.Λ := R.machine.ΛFin
  letI : Fintype R.machine.σ := R.machine.σFin
  { K := Stack R, Γ := Alphabet R, Λ := Label R, σ := Register R,
    k₀ := .inr (.inl .word), k₁ := answerTape R, main := next R, initialState := .inl none,
    Γk₀Fin := inferInstanceAs (Fintype Bool), m := instructions R }

def bank (R : Generator) (word coins answers : List Bool) (coinWidth calls count : Nat) (votes : List Bool) : Tapes R
  | .inl _ => []
  | .inr (.inl k) => (SATReportFrameTM.start word coins answers coinWidth calls).stk k
  | .inr (.inr (.inl .input)) => votes
  | .inr (.inr (.inr _)) => List.replicate count ()
  | _ => []

def ready (R : Generator) (word coins answers : List Bool) (coinWidth calls count : Nat) (votes : List Bool) : Cfg R :=
  ⟨some (next R), .inl none, bank R word coins answers coinWidth calls count votes⟩

def start (R : Generator) (word coins answers : List Bool) (coinWidth calls count : Nat) : Cfg R :=
  ready R word coins answers coinWidth calls count []

def stepTime (R : Generator) (word coins calls : Nat) :=
  SATReportFrameTM.timeBound word coins calls + R.clock.eval (4 * word + 2 * coins + calls + 3) + 3

open Polynomial in
def reportTime (R : Generator) (coins calls : Polynomial Nat) : Polynomial Nat :=
  let copies := C 2 * (coins + C 100)
  let size := C 4 * X + C 2 * coins + calls + C 3
  copies * (C 5 * X + C 3 * coins + C 2 * calls + C 12 + R.clock.comp size) + C 2 * copies + C 4

end

end NPOracle.SATReportTM
