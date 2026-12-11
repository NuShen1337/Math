import Theoretical.Machines.BitOracle.BitOracleRepeatModel
import Theoretical.Machines.SAT.RawSATBatchMachineModel
import Theoretical.Machines.BitOracle.BitMachineCleanModel

namespace NPOracle.RandomQuery

open Turing StateTransition Polynomial SATQueryCertificate RawSATBatch

noncomputable section

variable (G : Generator) (p q : Polynomial Nat)

inductive Ctrl where
  | header | body | load | gather | take | coins | emit | mark
  deriving DecidableEq

instance : Fintype Ctrl := Fintype.ofList [.header,.body,.load,.gather,.take,.coins,.emit,.mark]
  (by intro k; cases k <;> simp)

inductive Aux where
  | input | rev | coins | output
  deriving DecidableEq

instance : Fintype Aux := Fintype.ofList [.input,.rev,.coins,.output] (by intro k; cases k <;> simp)

def first (_ : Fin 1) := X + p
def second (_ : Fin 1) := q

abbrev Stack := G.machine.K ⊕ (Aux ⊕ (Bool × UnaryScheduleTM.Stack 1))
instance : DecidableEq (Stack G) :=
  letI : DecidableEq G.machine.K := G.machine.kDecidableEq
  letI : DecidableEq (Aux ⊕ (Bool × UnaryScheduleTM.Stack 1)) := inferInstance
  inferInstanceAs (DecidableEq (G.machine.K ⊕ (Aux ⊕ (Bool × UnaryScheduleTM.Stack 1))))
abbrev Alphabet : Stack G → Type
  | .inl k => G.machine.Γ k
  | .inr (.inl _) => Bool
  | .inr (.inr (_,k)) => UnaryScheduleTM.Alphabet k

abbrev Label := Ctrl ⊕ (G.machine.Λ ⊕ (UnaryScheduleTM.Label (first p) ⊕ UnaryScheduleTM.Label (second q)))
abbrev Reg := G.machine.σ ⊕ Option Bool
abbrev Code := TM2.Stmt (Alphabet G) (Label G p q) (Reg G)
abbrev Cfg := TM2.Cfg (Alphabet G) (Label G p q) (Reg G)
abbrev Tapes := ∀ k : Stack G, List (Alphabet G k)
abbrev Work := ∀ k : G.machine.K, List (G.machine.Γ k)
abbrev port (k : Aux) : Stack G := .inr (.inl k)
abbrev sched (b : Bool) (k : UnaryScheduleTM.Stack 1) : Stack G := .inr (.inr (b,k))
abbrev wordTape (b : Bool) := sched G b (.inl false)
abbrev countTape (b : Bool) := sched G b (.inr (.inr 0))
def readReg : Reg G → Option Bool := Sum.elim (fun _ => none) id

def left : StackPhaseLink.Phase (UnaryScheduleTM.Alphabet (n := 1)) (UnaryScheduleTM.Label (first p))
    (Option Bool) (Alphabet G) (Label G p q) (Reg G) where
  slot := sched G false
  alphabet _ := rfl
  label l := .inr (.inr (.inl l))
  stop := .inl .body
  load := readReg G
  save := .inr

def right : StackPhaseLink.Phase (UnaryScheduleTM.Alphabet (n := 1)) (UnaryScheduleTM.Label (second q))
    (Option Bool) (Alphabet G) (Label G p q) (Reg G) where
  slot := sched G true
  alphabet _ := rfl
  label l := .inr (.inr (.inr l))
  stop := .inl .take
  load := readReg G
  save := .inr

def core : StackPhaseLink.Phase G.machine.Γ G.machine.Λ G.machine.σ (Alphabet G) (Label G p q) (Reg G) where
  slot := .inl
  alphabet _ := rfl
  label l := .inr (.inl l)
  stop := .inl .gather
  load := Sum.elim id (fun _ => G.machine.initialState)
  save := .inl

def jump (l : Label G p q) : Code G p q := .load (fun _ => .inr none) (.goto fun _ => l)
def bit (r : Reg G) := (readReg G r).getD false
def pop (k : Aux) (y n : Code G p q) : Code G p q :=
  .pop (port G k) (fun _ b => .inr b) (.branch (fun r => (readReg G r).isSome) y n)

def takeBit (b : Bool) (dst : Aux) (again done : Ctrl) : Code G p q :=
  .pop (countTape G b) (fun _ u => .inr (some u.isSome))
    (.branch (bit G) (pop G p q .input (.push (port G dst) (bit G) (jump G p q (.inl again))) .halt)
      (jump G p q (.inl done)))

/-- Consume exactly the outer coins with the original word. On the
generated query, recompute the inner coin count and use only this many
fresh bits from the reserved suffix. -/
def instructions : Label G p q → Code G p q
  | .inr (.inl l) => StackPhaseLink.code (core G p q) (G.machine.m l)
  | .inr (.inr (.inl l)) => StackPhaseLink.code (left G p q) (UnaryScheduleTM.instructions (first p) l)
  | .inr (.inr (.inr l)) => StackPhaseLink.code (right G p q) (UnaryScheduleTM.instructions (second q) l)
  | .inl .header => pop G p q .input
      (.push (port G .rev) (bit G) (.branch (bit G)
        (.push (wordTape G false) (fun _ => true) (jump G p q (.inl .header)))
        (jump G p q ((left G p q).label (.inl false))))) .halt
  | .inl .body => takeBit G p q false .rev .body .load
  | .inl .load => pop G p q .rev
      (.push (.inl G.machine.k₀) (fun r => cast G.inputBool.symm (bit G r)) (jump G p q (.inl .load)))
      (.load (fun _ => .inl G.machine.initialState) (.goto fun _ => (core G p q).label G.machine.main))
  | .inl .gather => .pop (.inl G.machine.k₁) (fun _ b => .inr (b.map (cast G.outputBool)))
      (.branch (fun r => (readReg G r).isSome)
        (.push (port G .rev) (bit G) (.push (wordTape G true) (fun _ => true) (jump G p q (.inl .gather))))
        (jump G p q ((right G p q).label (.inl false))))
  | .inl .take => takeBit G p q true .coins .take .coins
  | .inl .coins => pop G p q .coins (.push (port G .output) (bit G) (jump G p q (.inl .coins)))
      (jump G p q (.inl .emit))
  | .inl .emit => pop G p q .rev (.push (port G .output) (bit G) (jump G p q (.inl .emit)))
      (.push (port G .output) (fun _ => false) (jump G p q (.inl .mark)))
  | .inl .mark => .pop (wordTape G true) (fun _ b => .inr b)
      (.branch (fun r => (readReg G r).isSome)
        (.push (port G .output) (fun _ => true) (jump G p q (.inl .mark))) .halt)

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin in
def machine : FinTM2 where
  K := Stack G
  Γ := Alphabet G
  Λ := Label G p q
  σ := Reg G
  k₀ := port G .input
  k₁ := port G .output
  main := .inl .header
  initialState := .inr none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions G p q

def inputSize := C 2 * X + C 1 + p
def bound := (generatorSize G).comp (inputSize p)
def reserve := q.comp (bound G p)
def time :=
  C 4 * X + C 2 * p + C 3 * bound G p + C 2 * reserve G p q + C 9 +
    UnaryScheduleTM.timeBound (first p) + G.clock.comp (inputSize p) +
    (UnaryScheduleTM.timeBound (second q)).comp (bound G p)

def clean := BitMachineClean.machine (machine G p q) (BitMachineClean.workSlots (machine G p q))
def clock := BitMachineClean.clock (machine G p q) (time G p q)

def RandomReduction (source target : List Bool → Prop) : Prop :=
  ∃ (F : Generator) (coins : Polynomial Nat), ∀ word : List Bool,
    3 * eventCount (Transcript (coins.eval word.length)) (fun tape =>
      BitOracleTime.characteristic target (F.generate (beforeInput word tape)) ≠
      BitOracleTime.characteristic source word) ≤ Fintype.card (Transcript (coins.eval word.length))

end

end NPOracle.RandomQuery
