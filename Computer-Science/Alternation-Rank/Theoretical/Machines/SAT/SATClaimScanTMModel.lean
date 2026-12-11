import Theoretical.Machines.SAT.SATRowFeedTMModel
import Theoretical.Machines.SAT.SATClaimRowTMModel

namespace NPOracle.SATClaimScanTM

open Turing SATQueryCertificate

noncomputable section

abbrev Stack (G : Generator) := SATClaimRowTM.Stack G ⊕ SATRowFeedTM.Stack
abbrev Label (G : Generator) := (Bool × SATRowFeedTM.Label) ⊕ ((Bool × SATClaimRowTM.Label G) ⊕ (Bool × Bool))
abbrev Register (G : Generator) := Option Bool ⊕ SATClaimRowTM.Register G

instance (G : Generator) : DecidableEq (Stack G) :=
  letI : DecidableEq (SATClaimRowTM.Stack G) := (SATClaimRowTM.machine G).kDecidableEq
  inferInstanceAs (DecidableEq (SATClaimRowTM.Stack G ⊕ SATRowFeedTM.Stack))

abbrev Alphabet (G : Generator) : Stack G → Type
  | .inl k => SATClaimRowTM.Alphabet G k
  | .inr k => SATRowFeedTM.Alphabet k

abbrev Cfg (G : Generator) := TM2.Cfg (Alphabet G) (Label G) (Register G)
abbrev Code (G : Generator) := TM2.Stmt (Alphabet G) (Label G) (Register G)
abbrev Tapes (G : Generator) := ∀ k : Stack G, List (Alphabet G k)
abbrev answerTape (G : Generator) : Stack G := .inl (SATClaimRowTM.answerTape G)

def feedSlot (G : Generator) : SATRowFeedTM.Stack → Stack G
  | .random => .inl (.inr (false, true))
  | .trace => .inl (SATClaimRowTM.traceTape G)
  | .past => .inl (.inl (.inr (.inl .before)))
  | k => .inr k

def feedPhase (G : Generator) (bad : Bool) : StackPhaseLink.Phase SATRowFeedTM.Alphabet SATRowFeedTM.Label
    (Option Bool) (Alphabet G) (Label G) (Register G) where
  slot := feedSlot G
  alphabet k := by cases k <;> rfl
  load := Sum.elim id (fun _ => none)
  save := .inl
  label l := .inl (bad,l)
  stop := .inr (.inr (false,bad))

def rowPhase (G : Generator) (bad : Bool) : StackPhaseLink.Phase (SATClaimRowTM.Alphabet G) (SATClaimRowTM.Label G)
    (SATClaimRowTM.Register G) (Alphabet G) (Label G) (Register G) where
  slot := .inl
  alphabet _ := rfl
  load := Sum.elim (fun _ => (SATClaimRowTM.machine G).initialState) id
  save := .inr
  label l := .inr (.inl (bad,l))
  stop := .inr (.inr (true,bad))

def instructions (G : Generator) : Label G → Code G
  | .inl (bad,l) => StackPhaseLink.code (feedPhase G bad) (SATRowFeedTM.instructions l)
  | .inr (.inl (bad,l)) => StackPhaseLink.code (rowPhase G bad) (SATClaimRowTM.instructions G l)
  | .inr (.inr (false,bad)) =>
      .branch (fun r => ((feedPhase G bad).load r).getD false)
        (.load (fun _ => .inr (SATClaimRowTM.machine G).initialState)
          (.goto fun _ => (rowPhase G bad).label (SATClaimRowTM.machine G).main))
        (.push (answerTape G) (fun _ => bad) (.load (fun _ => .inl none) .halt))
  | .inr (.inr (true,bad)) =>
      .pop (answerTape G) (fun _ b => .inl (some (bad || b.getD false)))
        (.branch (fun r => ((feedPhase G bad).load r).getD false)
          (.load (fun _ => .inl none) (.goto fun _ => .inl (true,.clearCoins)))
          (.load (fun _ => .inl none) (.goto fun _ => .inl (false,.clearCoins))))

def machine (G : Generator) : FinTM2 :=
  letI : Fintype (SATClaimRowTM.Stack G) := (SATClaimRowTM.machine G).kFin
  letI : Fintype (SATClaimRowTM.Label G) := (SATClaimRowTM.machine G).ΛFin
  letI : Fintype (SATClaimRowTM.Register G) := (SATClaimRowTM.machine G).σFin
  { K := Stack G, Γ := Alphabet G, Λ := Label G, σ := Register G,
    k₀ := .inr .answers, k₁ := answerTape G, main := .inl (false,.next), initialState := .inl none,
    Γk₀Fin := inferInstanceAs (Fintype Bool), m := instructions G }

def saved (G : Generator) (word witnesses : List Bool) (width : Nat) : Tapes G
  | .inl k => SATClaimRowTM.bank G word [] [] witnesses [] width [] k
  | .inr _ => []

def ready (G : Generator) (word coins answers witnesses : List Bool) (count coinWidth calls width : Nat)
    (bad : Bool) : Cfg G :=
  StackPhaseLink.image (feedPhase G bad) (saved G word witnesses width)
    (SATRowFeedTM.start coins answers count coinWidth calls)

def start (G : Generator) (word coins answers witnesses : List Bool) (count coinWidth calls width : Nat) : Cfg G :=
  ready G word coins answers witnesses count coinWidth calls width false

def endTapes (G : Generator) (word : List Bool) (coins calls width : Nat) (bad : Bool) : Tapes G
  | .inl k => SATClaimRowTM.bank G word [] [] [] [] width [bad] k
  | .inr .coinWidth => List.replicate coins ()
  | .inr .answerWidth => List.replicate calls ()
  | _ => []

def final (G : Generator) (word : List Bool) (coins calls width : Nat) (bad : Bool) : Cfg G :=
  ⟨none, .inl none, endTapes G word coins calls width bad⟩

def stepTime (coins calls row : Nat) := SATRowFeedTM.loadTime coins calls + 1 + row + 1 + SATRowFeedTM.clearTime coins calls

open Polynomial in
def scanTime (G : Generator) (coins calls : Polynomial Nat) : Polynomial Nat :=
  C 2 * (coins + C 100) * (C 3 * coins + C 3 * calls + C 9 + SATClaimRowTM.rowTime G coins calls) + C 2

end

end NPOracle.SATClaimScanTM
