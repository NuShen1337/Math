import Theoretical.Machines.Core.StackPhaseLink

namespace NPOracle.StackDisjunctionTM

open Turing

abbrev Stack (A B : FinTM2) := A.K ⊕ (B.K ⊕ Unit)
abbrev Label (A B : FinTM2) := A.Λ ⊕ (B.Λ ⊕ Bool)
abbrev Register (A B : FinTM2) := A.σ ⊕ (B.σ ⊕ Bool)
abbrev Alphabet (A B : FinTM2) : Stack A B → Type
  | .inl k => A.Γ k
  | .inr (.inl k) => B.Γ k
  | .inr (.inr _) => Bool

abbrev Code (A B : FinTM2) := TM2.Stmt (Alphabet A B) (Label A B) (Register A B)
abbrev Cfg (A B : FinTM2) := TM2.Cfg (Alphabet A B) (Label A B) (Register A B)
abbrev Tapes (A B : FinTM2) := ∀ k : Stack A B, List (Alphabet A B k)
abbrev answer (A B : FinTM2) : Stack A B := .inr (.inr ())

def left (A B : FinTM2) : StackPhaseLink.Phase A.Γ A.Λ A.σ (Alphabet A B) (Label A B) (Register A B) where
  slot := .inl
  alphabet _ := rfl
  load := Sum.elim id (fun _ => A.initialState)
  save := .inl
  label := .inl
  stop := .inr (.inr false)

def right (A B : FinTM2) : StackPhaseLink.Phase B.Γ B.Λ B.σ (Alphabet A B) (Label A B) (Register A B) where
  slot k := .inr (.inl k)
  alphabet _ := rfl
  load := Sum.elim (fun _ => B.initialState) (Sum.elim id (fun _ => B.initialState))
  save r := .inr (.inl r)
  label l := .inr (.inl l)
  stop := .inr (.inr true)

def flag {A B : FinTM2} : Register A B → Bool := Sum.elim (fun _ => false) (Sum.elim (fun _ => false) id)

def instructions (A B : FinTM2) (ha : A.Γ A.k₁ = Bool) (hb : B.Γ B.k₁ = Bool) : Label A B → Code A B
  | .inl l => StackPhaseLink.code (left A B) (A.m l)
  | .inr (.inl l) => StackPhaseLink.code (right A B) (B.m l)
  | .inr (.inr false) => .load (fun _ => .inr (.inl B.initialState)) (.goto fun _ => .inr (.inl B.main))
  | .inr (.inr true) =>
      .peek (.inl A.k₁) (fun _ b => .inr (.inr ((b.map (cast ha)).getD false)))
        (.peek (.inr (.inl B.k₁)) (fun r b => .inr (.inr (flag r || (b.map (cast hb)).getD false)))
          (.push (answer A B) flag (.load (fun _ => .inr (.inr false)) .halt)))

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin in
abbrev machine (A B : FinTM2) (ha : A.Γ A.k₁ = Bool) (hb : B.Γ B.k₁ = Bool) : FinTM2 where
  K := Stack A B
  Γ := Alphabet A B
  Λ := Label A B
  σ := Register A B
  k₀ := .inl A.k₀
  k₁ := answer A B
  main := .inl A.main
  initialState := .inl A.initialState
  Γk₀Fin := A.Γk₀Fin
  m := instructions A B ha hb

def bank (A B : FinTM2) (a : A.Cfg) (b : B.Cfg) : Tapes A B
  | .inl k => a.stk k
  | .inr (.inl k) => b.stk k
  | .inr (.inr _) => []

/-- Both callees start at their programs' entry points. Only their input
stacks, never any intermediate control state, appear in the initial bank. -/
def start (A B : FinTM2) (a : A.Cfg) (b : B.Cfg) : Cfg A B :=
  ⟨some (.inl A.main), .inl A.initialState, bank A B a b⟩

end NPOracle.StackDisjunctionTM
