import Theoretical.Rank.RankSegments

namespace NPOracle.NondeterministicTime.Branch

open Turing StateTransition TodaExistential.Timed Segment

variable (A B : Verifier)

inductive Control where
  | guess | restore | report
  deriving DecidableEq

instance : Fintype Control :=
  Fintype.ofList [.guess,.restore,.report] (by intro i; cases i <;> simp)

abbrev Stack := A.tm.K ⊕ B.tm.K
abbrev Alphabet : Stack A B → Type
  | .inl k => A.tm.Γ k
  | .inr k => B.tm.Γ k
abbrev Label := A.tm.Λ ⊕ B.tm.Λ ⊕ Control
abbrev Reg := A.tm.σ ⊕ B.tm.σ ⊕ Option Bool
abbrev Tapes := ∀ k : Stack A B, List (Alphabet A B k)
abbrev Work := ∀ k, List (A.tm.Γ k)
abbrev Code := TM2.Stmt (Alphabet A B) (Label A B) (Reg A B)
abbrev Cfg := TM2.Cfg (Alphabet A B) (Label A B) (Reg A B)

instance : DecidableEq (Stack A B) :=
  letI := A.tm.kDecidableEq
  letI := B.tm.kDecidableEq
  inferInstanceAs (DecidableEq (A.tm.K ⊕ B.tm.K))

def front : StackPhaseLink.Phase A.tm.Γ A.tm.Λ A.tm.σ (Alphabet A B) (Label A B) (Reg A B) where
  slot := .inl
  alphabet _ := rfl
  load := Sum.elim id (fun _ => A.tm.initialState)
  save := .inl
  label := .inl
  stop := .inr (.inr .guess)

def back : StackPhaseLink.Phase B.tm.Γ B.tm.Λ B.tm.σ (Alphabet A B) (Label A B) (Reg A B) where
  slot := .inr
  alphabet _ := rfl
  load := Sum.elim (fun _ => B.tm.initialState) (Sum.elim id (fun _ => B.tm.initialState))
  save r := .inr (.inl r)
  label l := .inr (.inl l)
  stop := .inr (.inr .report)

def digit : Reg A B → Option Bool := Sum.elim (fun _ => none) (Sum.elim (fun _ => none) id)

def next (c : Control) : Code A B :=
  .load (fun _ => .inl A.tm.initialState) (.goto fun _ => .inr (.inr c))

/-- A supplies a unary witness length followed by the reversed input
frame. Each marker consumes exactly one free choice. -/
def control (bit : Bool) : Control → Code A B
  | .guess => .pop (.inl A.tm.k₁) (fun _ b => .inr (.inr (b.map A.output)))
      (.branch (fun r => (digit A B r).getD false)
        (.push (.inr B.tm.k₀) (fun _ => B.input.symm bit) (next A B .guess))
        (next A B .restore))
  | .restore => .pop (.inl A.tm.k₁) (fun _ b => .inr (.inr (b.map A.output)))
      (.branch (fun r => (digit A B r).isSome)
        (.push (.inr B.tm.k₀) (fun r => B.input.symm ((digit A B r).getD false)) (next A B .restore))
        (.load (fun _ => .inr (.inl B.tm.initialState)) (.goto fun _ => .inr (.inl B.tm.main))))
  | .report => .peek (.inr B.tm.k₁) (fun _ b => .inr (.inr (b.map B.output))) .halt

def instructions (bit : Bool) : Label A B → Code A B
  | .inl l => StackPhaseLink.code (front A B) (A.tm.m l)
  | .inr (.inl l) => StackPhaseLink.code (back A B) (B.tm.m l)
  | .inr (.inr c) => control A B bit c

@[instance_reducible] private noncomputable def finite (k : A.tm.K) : Fintype (A.tm.Γ k) :=
  letI := A.symbolEq k
  Fintype.ofList (A.symbolEnum k).entries (A.symbolEnum k).complete

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin in
noncomputable def machine : Machine where
  base := {
    K := Stack A B
    Γ := Alphabet A B
    Λ := Label A B
    σ := Reg A B
    k₀ := .inl A.tm.k₀
    k₁ := .inr B.tm.k₁
    main := .inl A.tm.main
    initialState := .inl A.tm.initialState
    Γk₀Fin := A.tm.Γk₀Fin
    m := instructions A B false }
  workAlphabets := fun
    | .inl k => finite A k
    | .inr k => finite B k
  inputAlphabet := A.input
  Choice := Bool
  choiceFinite := inferInstance
  instructions := instructions A B
  accept r := (digit A B r).getD false

end NPOracle.NondeterministicTime.Branch
