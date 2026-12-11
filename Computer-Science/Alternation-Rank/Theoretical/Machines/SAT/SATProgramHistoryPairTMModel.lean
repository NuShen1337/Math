import Theoretical.Machines.SAT.SATProgramHistoryCallTMModel
import Theoretical.Rank.SignedHistoryCompareTMModel

namespace NPOracle.SATProgramHistoryPairTM

open Turing SATQueryCertificate

noncomputable section

abbrev Stack (G : Generator) := SignedHistoryCompareTM.Stack ⊕ SATProgramHistoryCallTM.Stack G
abbrev Alphabet (G : Generator) : Stack G → Type
  | .inl k => SignedHistoryCompareTM.Alphabet k
  | .inr k => SATProgramHistoryCallTM.Alphabet G k
abbrev Label (G : Generator) := SignedHistoryCompareTM.Label ⊕
  ((Bool × SATProgramHistoryCallTM.Label G) ⊕ Option Bool)
abbrev Register (G : Generator) := SignedHistoryCompareTM.Register ⊕
  (SATProgramHistoryCallTM.Register G ⊕ Option Bool)
abbrev Code (G : Generator) := TM2.Stmt (Alphabet G) (Label G) (Register G)
abbrev Cfg (G : Generator) := TM2.Cfg (Alphabet G) (Label G) (Register G)
abbrev Tapes (G : Generator) := (k : Stack G) → List (Alphabet G k)

instance (G : Generator) : DecidableEq (Stack G) :=
  letI := G.machine.kDecidableEq
  letI : DecidableEq (SATProgramHistoryCallTM.Stack G) := inferInstance
  inferInstanceAs (DecidableEq (SignedHistoryCompareTM.Stack ⊕ SATProgramHistoryCallTM.Stack G))

def historyLane (right : Bool) : SignedHistoryCompareTM.Lane := if right then .right else .left
def historyBits (right : Bool) (rows : List SignedHistoryCompareTM.Row) : List Bool :=
  SignedHistoryCompareTM.plate rows (historyLane right)
def compareDone (G : Generator) : Label G := .inr (.inr none)
def afterCall (G : Generator) (right : Bool) : Label G := .inr (.inr (some right))
def beginCall (G : Generator) (right : Bool) : Code G :=
  .load (fun _ => .inr (.inl (.inl none))) (.goto fun _ => .inr (.inl (right,.inl (0,false))))
def endWith (G : Generator) (result : Bool) : Code G := .load (fun _ => .inr (.inr (some result))) .halt
def bit (G : Generator) : Register G → Option Bool := Sum.elim (fun _ => none) (Sum.elim (fun _ => none) id)

def comparePhase (G : Generator) : StackPhaseLink.Phase SignedHistoryCompareTM.Alphabet SignedHistoryCompareTM.Label
    SignedHistoryCompareTM.Register (Alphabet G) (Label G) (Register G) where
  slot := .inl
  alphabet _ := rfl
  load := Sum.elim id (fun _ => {})
  save := .inl
  label := .inl
  stop := compareDone G

def callSlot (G : Generator) (right : Bool) : SATProgramHistoryCallTM.Stack G → Stack G
  | .inl (.source .history) => .inl (false,historyLane right)
  | k => .inr k

theorem callAlphabet (G : Generator) (right : Bool) (k : SATProgramHistoryCallTM.Stack G) :
    SATProgramHistoryCallTM.Alphabet G k = Alphabet G (callSlot G right k) := by
  rcases k with (k|k)
  · cases k with
    | source k => cases k <;> rfl
    | scratch k => rfl
    | target k => rfl
  · rfl

def callPhase (G : Generator) (right : Bool) : StackPhaseLink.Phase (SATProgramHistoryCallTM.Alphabet G)
    (SATProgramHistoryCallTM.Label G) (SATProgramHistoryCallTM.Register G)
    (Alphabet G) (Label G) (Register G) where
  slot := callSlot G right
  alphabet := callAlphabet G right
  load := Sum.elim (fun _ => .inl none) (Sum.elim id (fun _ => .inl none))
  save x := .inr (.inl x)
  label l := .inr (.inl (right,l))
  stop := afterCall G right

def instructions (G : Generator) : Label G → Code G
  | .inl l => StackPhaseLink.code (comparePhase G) (SignedHistoryCompareTM.instructions l)
  | .inr (.inl (right,l)) => StackPhaseLink.code (callPhase G right) (SATProgramHistoryCallTM.instructions G l)
  | .inr (.inr none) => .branch (fun r => ((comparePhase G).load r).okay) (beginCall G false) (endWith G true)
  | .inr (.inr (some right)) =>
    .pop (.inr (SATProgramHistoryCallTM.output G)) (fun _ x => .inr (.inr x))
      (.branch (fun r => (bit G r).isNone) (endWith G false)
        (if right then .halt else .branch (fun r => (bit G r).getD false) (beginCall G true) (endWith G true)))

def machine (G : Generator) : FinTM2 :=
  letI := G.machine.kFin
  letI := G.machine.ΛFin
  letI := G.machine.σFin
  { K := Stack G
    k₀ := .inr (.inl (.source .source))
    k₁ := .inr (.inl (.source .source))
    Γ := Alphabet G
    Λ := Label G
    main := .inl .scan
    σ := Register G
    initialState := .inl {}
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := instructions G }

def tapes (G : Generator) (raw : List Bool) (i : Nat) (rows : List SignedHistoryCompareTM.Row) : Tapes G
  | .inl k => (SignedHistoryCompareTM.start rows).stk k
  | .inr k => SATProgramHistoryCallTM.saved G raw [] i k

def start (G : Generator) (raw : List Bool) (i : Nat) (rows : List SignedHistoryCompareTM.Row) : Cfg G :=
  ⟨some (.inl .scan),.inl {},tapes G raw i rows⟩

def final (G : Generator) (raw : List Bool) (i : Nat) (rows : List SignedHistoryCompareTM.Row) (b : Bool) : Cfg G :=
  ⟨none,.inr (.inr (some b)),tapes G raw i rows⟩

def pairBit (compare left right : Bool) : Bool := !compare || !left || right

def pairTime (G : Generator) (width size leftSolve rightSolve : Nat) : Nat :=
  2*width+2 + SATProgramHistoryCallTM.callTime G size leftSolve +
    SATProgramHistoryCallTM.callTime G size rightSolve + 3

end

end NPOracle.SATProgramHistoryPairTM
