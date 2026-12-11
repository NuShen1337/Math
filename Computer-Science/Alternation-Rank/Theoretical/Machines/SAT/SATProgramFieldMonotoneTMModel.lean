import Theoretical.Machines.SAT.SATProgramHistoryPairTMModel
import Theoretical.Machines.Core.HistoryPairCounterTMModel

namespace NPOracle.SATProgramFieldMonotoneTM

open Turing SATQueryCertificate

noncomputable section

abbrev Stack (G : Generator) := SATProgramHistoryPairTM.Stack G ⊕ Unit
abbrev Alphabet (G : Generator) : Stack G → Type
  | .inl k => SATProgramHistoryPairTM.Alphabet G k
  | .inr _ => Unit
abbrev Label (G : Generator) := SATProgramHistoryPairTM.Label G ⊕ (HistoryPairCounterTM.Label ⊕ Bool)
abbrev Register (G : Generator) := SATProgramHistoryPairTM.Register G ⊕ Option Bool
abbrev Cfg (G : Generator) := TM2.Cfg (Alphabet G) (Label G) (Register G)
abbrev Code (G : Generator) := TM2.Stmt (Alphabet G) (Label G) (Register G)
abbrev Tapes (G : Generator) := (k : Stack G) → List (Alphabet G k)

instance (G : Generator) : DecidableEq (Stack G) :=
  letI := (SATProgramHistoryPairTM.machine G).kDecidableEq
  inferInstanceAs (DecidableEq (SATProgramHistoryPairTM.Stack G ⊕ Unit))

def pairPhase (G : Generator) : StackPhaseLink.Phase (SATProgramHistoryPairTM.Alphabet G)
    (SATProgramHistoryPairTM.Label G) (SATProgramHistoryPairTM.Register G) (Alphabet G) (Label G) (Register G) where
  slot := .inl
  alphabet _ := rfl
  load := Sum.elim id (fun _ => .inl {})
  save := .inl
  label := .inl
  stop := .inr (.inr false)

def counterSlot (G : Generator) : HistoryPairCounterTM.Stack → Stack G
  | .left => .inl (.inl (false,.left))
  | .right => .inl (.inl (false,.right))
  | .carry => .inr ()

def counterPhase (G : Generator) : StackPhaseLink.Phase HistoryPairCounterTM.Alphabet HistoryPairCounterTM.Label
    HistoryPairCounterTM.Register (Alphabet G) (Label G) (Register G) where
  slot := counterSlot G
  alphabet k := by cases k <;> rfl
  load := Sum.elim (fun _ => none) id
  save := .inr
  label l := .inr (.inl l)
  stop := .inr (.inr true)

def finish (G : Generator) (b : Bool) : Code G := .load (fun _ => .inr (some b)) .halt

def instructions (G : Generator) : Label G → Code G
  | .inl l => StackPhaseLink.code (pairPhase G) (SATProgramHistoryPairTM.instructions G l)
  | .inr (.inl l) => StackPhaseLink.code (counterPhase G) (HistoryPairCounterTM.instructions l)
  | .inr (.inr false) => .branch (fun r => (SATProgramHistoryPairTM.bit G ((pairPhase G).load r)).getD false)
    (.load (fun _ => .inr none) (.goto fun _ => .inr (.inl (.inl (true,.increment))))) (finish G false)
  | .inr (.inr true) => .branch (fun r => ((counterPhase G).load r).isSome)
    (.load (fun _ => .inl (.inl {})) (.goto fun _ => .inl (.inl .scan))) (finish G true)

def machine (G : Generator) : FinTM2 :=
  letI : Fintype (SATProgramHistoryPairTM.Stack G) := (SATProgramHistoryPairTM.machine G).kFin
  letI : Fintype (SATProgramHistoryPairTM.Label G) := (SATProgramHistoryPairTM.machine G).ΛFin
  letI : Fintype (SATProgramHistoryPairTM.Register G) := (SATProgramHistoryPairTM.machine G).σFin
  { K := Stack G
    k₀ := .inl (.inr (.inl (.source .source)))
    k₁ := .inl (.inr (.inl (.source .source)))
    Γ := Alphabet G
    Λ := Label G
    main := .inl (.inl .scan)
    σ := Register G
    initialState := .inl (.inl {})
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := instructions G }

def pairBank (G : Generator) (raw : List Bool) (i : Nat) (pos neg p q : List Bool) : SATProgramHistoryPairTM.Tapes G
  | .inl (false,.left) => p
  | .inl (false,.right) => q
  | .inl (false,.positive) => pos
  | .inl (false,.negative) => neg
  | .inl (true,_) => []
  | .inr k => SATProgramHistoryCallTM.saved G raw [] i k

def bank (G : Generator) (raw : List Bool) (i : Nat) (pos neg p q : List Bool) (carry : List Unit := []) : Tapes G
  | .inl k => pairBank G raw i pos neg p q k
  | .inr _ => carry

def ready (G : Generator) (raw : List Bool) (i : Nat) (pos neg p q : List Bool) : Cfg G :=
  ⟨some (.inl (.inl .scan)),.inl (.inl {}),bank G raw i pos neg p q⟩

def start (G : Generator) (raw : List Bool) (i : Nat) (pos neg : List Bool) : Cfg G :=
  ready G raw i pos neg (List.replicate i false) (List.replicate i false)

def accepted {G : Generator} (c : Cfg G) : Bool := (Sum.elim (fun _ => none) id c.var).getD false

end

end NPOracle.SATProgramFieldMonotoneTM
