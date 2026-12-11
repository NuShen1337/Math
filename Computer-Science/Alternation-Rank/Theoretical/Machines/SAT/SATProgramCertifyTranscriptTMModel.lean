import Theoretical.Machines.SAT.SATProgramHistoryCallTMModel

namespace NPOracle.SATProgramCertifyTranscriptTM

open Turing SATQueryCertificate

noncomputable section

inductive Control where
  | next | afterQuery | reverse (bit : Bool) | restore
  deriving DecidableEq, Fintype

abbrev Stack (G : Generator) := SATProgramHistoryCallTM.Stack G ⊕ Bool
abbrev Alphabet (G : Generator) : Stack G → Type
  | .inl k => SATProgramHistoryCallTM.Alphabet G k
  | .inr _ => Bool
abbrev Label (G : Generator) := SATProgramHistoryCallTM.Label G ⊕ Control
abbrev Register (G : Generator) := SATProgramHistoryCallTM.Register G ⊕ Option Bool
abbrev Cfg (G : Generator) := TM2.Cfg (Alphabet G) (Label G) (Register G)
abbrev Code (G : Generator) := TM2.Stmt (Alphabet G) (Label G) (Register G)
abbrev Tapes (G : Generator) := (k : Stack G) → List (Alphabet G k)

instance (G : Generator) : DecidableEq (Stack G) :=
  letI : DecidableEq (SATProgramHistoryCallTM.Stack G) := (SATProgramHistoryCallTM.machine G).kDecidableEq
  inferInstanceAs (DecidableEq (SATProgramHistoryCallTM.Stack G ⊕ Bool))

def word (G : Generator) : Stack G := .inr false
def scratch (G : Generator) : Stack G := .inr true
def history (G : Generator) : Stack G := .inl (.inl (.source .history))
def index (G : Generator) : Stack G := .inl (.inl (.source .index))
def archive (G : Generator) : Stack G := .inl (.inl (.source .source))

def callPhase (G : Generator) : StackPhaseLink.Phase (SATProgramHistoryCallTM.Alphabet G)
    (SATProgramHistoryCallTM.Label G) (SATProgramHistoryCallTM.Register G) (Alphabet G) (Label G) (Register G) where
  slot := .inl
  alphabet _ := rfl
  load := Sum.elim id (fun _ => .inl none)
  save := .inl
  label := .inl
  stop := .inr .afterQuery

def verdict {G : Generator} : Register G → Option Bool := Sum.elim (fun _ => none) id

def jump (G : Generator) (l : Control) : Code G := .load (fun _ => .inr none) (.goto fun _ => .inr l)
def finish (G : Generator) (ok : Bool) : Code G := .load (fun _ => .inr (some ok)) .halt

def instructions (G : Generator) : Label G → Code G
  | .inl l => StackPhaseLink.code (callPhase G) (SATProgramHistoryCallTM.instructions G l)
  | .inr .next => .pop (word G) (fun _ b => .inr b)
      (.branch (fun r => verdict r == some true)
        (.load (fun _ => .inl (.inl none)) (.goto fun _ => .inl (.inl (0,false))))
        (.branch (fun r => verdict r == some false) (jump G (.reverse false)) (finish G true)))
  | .inr .afterQuery => .pop (.inl (SATProgramHistoryCallTM.output G)) (fun _ b => .inr b)
      (.branch (fun r => verdict r == some true) (jump G (.reverse true)) (finish G false))
  | .inr (.reverse b) => .pop (history G) (fun _ b => .inr b)
      (.branch (fun r => (verdict r).isSome)
        (.push (scratch G) (fun r => (verdict r).getD false) (jump G (.reverse b)))
        (.push (history G) (fun _ => b) (jump G .restore)))
  | .inr .restore => .pop (scratch G) (fun _ b => .inr b)
      (.branch (fun r => (verdict r).isSome)
        (.push (history G) (fun r => (verdict r).getD false) (jump G .restore))
        (.push (index G) (fun _ => ()) (jump G .next)))

def machine (G : Generator) : FinTM2 :=
  letI : Fintype (SATProgramHistoryCallTM.Stack G) := (SATProgramHistoryCallTM.machine G).kFin
  letI : Fintype (SATProgramHistoryCallTM.Label G) := (SATProgramHistoryCallTM.machine G).ΛFin
  letI : Fintype (SATProgramHistoryCallTM.Register G) := (SATProgramHistoryCallTM.machine G).σFin
  { K := Stack G, k₀ := word G, k₁ := word G, Γ := Alphabet G, Λ := Label G, main := .inr .next,
    σ := Register G, initialState := .inr none, Γk₀Fin := inferInstanceAs (Fintype Bool), m := instructions G }

def bank (G : Generator) (raw past future rev : List Bool) (i : Nat) : Tapes G
  | .inl k => SATProgramHistoryCallTM.saved G raw past i k
  | .inr false => future
  | .inr true => rev

def ready (G : Generator) (l : Control) (raw past future rev : List Bool) (i : Nat) : Cfg G :=
  ⟨some (.inr l),.inr none,bank G raw past future rev i⟩

def start (G : Generator) (raw transcript : List Bool) : Cfg G := ready G .next raw [] transcript [] 0

def finished (G : Generator) (raw past future : List Bool) (i : Nat) (ok : Bool) : Cfg G :=
  ⟨none,.inr (some ok),bank G raw past future [] i⟩

def coordinateClock (G : Generator) (size solve : Nat) := SATProgramHistoryCallTM.callTime G size solve+2*size+4

end

end NPOracle.SATProgramCertifyTranscriptTM
