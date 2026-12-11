import Theoretical.Machines.SAT.SATProgramCertifyTranscriptTMModel

namespace NPOracle.SATProgramCertifyRowsTM

open Turing SATQueryCertificate

noncomputable section

inductive Work where
  | witness | width | widthScratch | reversed
  deriving DecidableEq

instance : Fintype Work := Fintype.ofList [.witness,.width,.widthScratch,.reversed] (by intro w; cases w <;> simp)

abbrev WorkAlphabet : Work → Type
  | .width | .widthScratch => Unit
  | _ => Bool

inductive Control where
  | next | read | rewind | afterRow | clearHistory | clearIndex
  deriving DecidableEq

instance : Fintype Control := Fintype.ofList [.next,.read,.rewind,.afterRow,.clearHistory,.clearIndex]
  (by intro l; cases l <;> simp)

abbrev Stack (G : Generator) := SATProgramCertifyTranscriptTM.Stack G ⊕ Work
abbrev Alphabet (G : Generator) : Stack G → Type
  | .inl k => SATProgramCertifyTranscriptTM.Alphabet G k
  | .inr k => WorkAlphabet k
abbrev Label (G : Generator) := SATProgramCertifyTranscriptTM.Label G ⊕ Control
abbrev Register (G : Generator) := SATProgramCertifyTranscriptTM.Register G ⊕ Option Bool
abbrev Cfg (G : Generator) := TM2.Cfg (Alphabet G) (Label G) (Register G)
abbrev Code (G : Generator) := TM2.Stmt (Alphabet G) (Label G) (Register G)
abbrev Tapes (G : Generator) := (k : Stack G) → List (Alphabet G k)

instance (G : Generator) : DecidableEq (Stack G) :=
  letI : DecidableEq (SATProgramCertifyTranscriptTM.Stack G) := (SATProgramCertifyTranscriptTM.machine G).kDecidableEq
  inferInstanceAs (DecidableEq (SATProgramCertifyTranscriptTM.Stack G ⊕ Work))

def rowPhase (G : Generator) : StackPhaseLink.Phase (SATProgramCertifyTranscriptTM.Alphabet G)
    (SATProgramCertifyTranscriptTM.Label G) (SATProgramCertifyTranscriptTM.Register G) (Alphabet G) (Label G) (Register G) where
  slot := .inl
  alphabet _ := rfl
  load := Sum.elim id (fun _ => .inr none)
  save := .inl
  label := .inl
  stop := .inr .afterRow

def verdict {G : Generator} : Register G → Option Bool := Sum.elim (fun _ => none) id

def jump (G : Generator) (l : Control) : Code G := .load (fun _ => .inr none) (.goto fun _ => .inr l)
def finish (G : Generator) (b : Bool) : Code G := .load (fun _ => .inr (some b)) .halt

def instructions (G : Generator) : Label G → Code G
  | .inl l => StackPhaseLink.code (rowPhase G) (SATProgramCertifyTranscriptTM.instructions G l)
  | .inr .next => .peek (.inr .width) (fun _ u => .inr (some u.isSome))
      (.branch (fun r => (verdict r).getD false)
        (.peek (.inr .witness) (fun _ b => .inr b)
          (.branch (fun r => (verdict r).isSome) (jump G .read) (finish G true))) (finish G true))
  | .inr .read => .pop (.inr .width) (fun _ u => .inr (some u.isSome))
      (.branch (fun r => (verdict r).getD false)
        (.pop (.inr .witness) (fun _ b => .inr b)
          (.branch (fun r => (verdict r).isSome)
            (.push (.inr .reversed) (fun r => (verdict r).getD false)
              (.push (.inr .widthScratch) (fun _ => ()) (jump G .read))) (finish G false)))
        (jump G .rewind))
  | .inr .rewind => .pop (.inr .reversed) (fun _ b => .inr b)
      (.branch (fun r => (verdict r).isSome)
        (.pop (.inr .widthScratch) (fun r _ => r)
          (.push (.inr .width) (fun _ => ())
            (.push (.inl (SATProgramCertifyTranscriptTM.word G)) (fun r => (verdict r).getD false) (jump G .rewind))))
        (.load (fun _ => .inl (.inr none)) (.goto fun _ => .inl (.inr .next))))
  | .inr .afterRow => .branch (fun r => (SATProgramCertifyTranscriptTM.verdict ((rowPhase G).load r)).getD false)
      (jump G .clearHistory) (finish G false)
  | .inr .clearHistory => .pop (.inl (SATProgramCertifyTranscriptTM.history G)) (fun _ b => .inr b)
      (.branch (fun r => (verdict r).isSome) (jump G .clearHistory) (jump G .clearIndex))
  | .inr .clearIndex => .pop (.inl (SATProgramCertifyTranscriptTM.index G)) (fun _ u => .inr (some u.isSome))
      (.branch (fun r => (verdict r).getD false) (jump G .clearIndex) (jump G .next))

def machine (G : Generator) : FinTM2 :=
  letI : Fintype (SATProgramCertifyTranscriptTM.Stack G) := (SATProgramCertifyTranscriptTM.machine G).kFin
  letI : Fintype (SATProgramCertifyTranscriptTM.Label G) := (SATProgramCertifyTranscriptTM.machine G).ΛFin
  letI : Fintype (SATProgramCertifyTranscriptTM.Register G) := (SATProgramCertifyTranscriptTM.machine G).σFin
  { K := Stack G, k₀ := .inr .witness, k₁ := .inr .witness, Γ := Alphabet G, Λ := Label G,
    main := .inr .next, σ := Register G, initialState := .inr none, Γk₀Fin := inferInstanceAs (Fintype Bool),
    m := instructions G }

def bank (G : Generator) (raw history word rest rev : List Bool) (i : Nat) (width count : List Unit) : Tapes G
  | .inl k => SATProgramCertifyTranscriptTM.bank G raw history word [] i k
  | .inr .witness => rest
  | .inr .width => width
  | .inr .widthScratch => count
  | .inr .reversed => rev

def ready (G : Generator) (l : Control) (raw history word rest rev : List Bool) (i : Nat) (width count : List Unit) : Cfg G :=
  ⟨some (.inr l),.inr none,bank G raw history word rest rev i width count⟩

def start (G : Generator) (fields witness : List Bool) (n : Nat) : Cfg G :=
  ready G .next fields [] [] witness [] 0 (List.replicate n ()) []

def done (G : Generator) (t : Tapes G) (b : Bool) : Cfg G := ⟨none,.inr (some b),t⟩

end

end NPOracle.SATProgramCertifyRowsTM
