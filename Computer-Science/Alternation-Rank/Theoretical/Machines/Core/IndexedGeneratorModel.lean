import Theoretical.Machines.SAT.SATQueryCertificateModel
import Theoretical.Machines.BitOracle.BitMachineCleanModel
import Theoretical.Machines.Core.UnaryScheduleTMModel

namespace NPOracle.IndexedGenerator

open Turing StateTransition Polynomial SATQueryCertificate

noncomputable section

variable (G : Generator) (p : Polynomial Nat)

def chunks (w : List Bool) (k : Nat) :=
  (List.range k).flatMap fun i => G.generate (ThresholdEncoding.unary i ++ w)

def Emits : Prop :=
  ∃ F : Generator, ∀ w : List Bool, F.generate w = chunks G w (p.eval w.length)

inductive Aux where
  | scratch | collected | result
  deriving DecidableEq

instance : Fintype Aux := Fintype.ofList [.scratch, .collected, .result] (by intro a; cases a <;> simp)

inductive Control where
  | start | next | copy | restore | drain | finish
  deriving DecidableEq

instance : Fintype Control := Fintype.ofList [.start, .next, .copy, .restore, .drain, .finish]
  (by intro c; cases c <;> simp)

def plan (_ : Fin 1) := p

abbrev Stack := G.machine.K ⊕ (Aux ⊕ UnaryScheduleTM.Stack 1)
instance : DecidableEq (Stack G) :=
  letI := G.machine.kDecidableEq
  letI : DecidableEq (Aux ⊕ UnaryScheduleTM.Stack 1) := inferInstance
  inferInstanceAs (DecidableEq (G.machine.K ⊕ (Aux ⊕ UnaryScheduleTM.Stack 1)))

abbrev Label := Control ⊕ (G.machine.Λ ⊕ UnaryScheduleTM.Label (plan p))
abbrev Reg := G.machine.σ ⊕ Option Bool

abbrev Alphabet : Stack G → Type
  | .inl k => G.machine.Γ k
  | .inr (.inl _) => Bool
  | .inr (.inr k) => UnaryScheduleTM.Alphabet k

abbrev Cfg := TM2.Cfg (Alphabet G) (Label G p) (Reg G)
abbrev Code := TM2.Stmt (Alphabet G) (Label G p) (Reg G)
abbrev Tapes := (k : Stack G) → List (Alphabet G k)
abbrev Work := (k : G.machine.K) → List (G.machine.Γ k)
abbrev aux (a : Aux) : Stack G := .inr (.inl a)
abbrev sched (k : UnaryScheduleTM.Stack 1) : Stack G := .inr (.inr k)
abbrev source : Stack G := sched G (.inl false)
abbrev counter : Stack G := sched G (.inr (.inr 0))

def saved : Reg G → Option Bool := Sum.elim (fun _ => none) id

def workPhase : StackPhaseLink.Phase G.machine.Γ G.machine.Λ G.machine.σ (Alphabet G) (Label G p) (Reg G) where
  slot := .inl
  alphabet _ := rfl
  label l := .inr (.inl l)
  load := Sum.elim id (fun _ => G.machine.initialState)
  save := .inl
  stop := .inl .drain

def schedulePhase : StackPhaseLink.Phase (UnaryScheduleTM.Alphabet (n := 1))
    (UnaryScheduleTM.Label (plan p)) (Option Bool) (Alphabet G) (Label G p) (Reg G) where
  slot := sched G
  alphabet _ := rfl
  label l := .inr (.inr l)
  load := saved G
  save := .inr
  stop := .inl .start

def jump (l : Control) : Code G p := .load (fun _ => .inr none) (.goto fun _ => .inl l)
def bit (r : Reg G) := (saved G r).getD false
def present (r : Reg G) := (saved G r).isSome

/-- After the schedule, the original stack holds the word. Each pass
restores its indexed copy and adds a leading one for the next call. -/
def control : Control → Code G p
  | .start => .push (source G) (fun _ => false) (jump G p .next)
  | .next => .pop (counter G) (fun _ v => .inr (v.map fun _ => true))
      (.branch (present G) (jump G p .copy) (jump G p .finish))
  | .copy => .pop (source G) (fun _ b => .inr b) (.branch (present G)
      (.push (aux G .scratch) (bit G) (jump G p .copy)) (jump G p .restore))
  | .restore => .pop (aux G .scratch) (fun _ b => .inr b) (.branch (present G)
      (.push (source G) (bit G) (.push (.inl G.machine.k₀) (fun r => cast G.inputBool.symm (bit G r))
        (jump G p .restore)))
      (.push (source G) (fun _ => true) (.load (fun _ => .inl G.machine.initialState)
        (.goto fun _ => .inr (.inl G.machine.main)))))
  | .drain => .pop (.inl G.machine.k₁) (fun _ b => .inr (b.map (cast G.outputBool)))
      (.branch (present G) (.push (aux G .collected) (bit G) (jump G p .drain)) (jump G p .next))
  | .finish => .pop (aux G .collected) (fun _ b => .inr b) (.branch (present G)
      (.push (aux G .result) (bit G) (jump G p .finish)) (.load (fun _ => .inr none) .halt))

def instructions : Label G p → Code G p
  | .inl c => control G p c
  | .inr (.inl l) => StackPhaseLink.code (workPhase G p) (G.machine.m l)
  | .inr (.inr l) => StackPhaseLink.code (schedulePhase G p) (UnaryScheduleTM.instructions (plan p) l)

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin in
def machine : FinTM2 where
  K := Stack G
  Γ := Alphabet G
  Λ := Label G p
  σ := Reg G
  k₀ := source G
  k₁ := aux G .result
  main := .inr (.inr (.inl false))
  initialState := .inr none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions G p

def width := p + 1 + X
def perCall := 2 * width p + 4 + G.clock.comp (width p) + 2 * G.queryClock.comp (width p)
def time := UnaryScheduleTM.timeBound (plan p) + 1 + p * perCall G p + 2

def clean := BitMachineClean.machine (machine G p) (BitMachineClean.workSlots (machine G p))
def clock := BitMachineClean.clock (machine G p) (time G p)

end

end NPOracle.IndexedGenerator
