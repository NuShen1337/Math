import Statement.Inverse.Counter.CounterData

/-! # Dyadic counters, state indicators and zero tests -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R] [Algebra ℂ R]
  {D : Scale R} {A B X Y Z : R}
  {a b c s x y z r : ℝ} {t n k : ℕ}

abbrev Ctrl (Q K : Type) := Q ⊕ K
abbrev Panel (Q K V : Type) := Ctrl Q K ⊕ K ⊕ K ⊕ V
abbrev Tests (Q K J : Type) := (Bool × K) ⊕ (Q × Bool) × (Ctrl Q K ⊕ J)
abbrev TableCode (Q V J : Type) := Q × Bool → J → Expr (Bool × V)

def register (i : Ctrl Q K) : Panel Q K V := .inl i
def flag (i : K) : Panel Q K V := .inr (.inl i)
def slack (i : K) : Panel Q K V := .inr (.inr (.inl i))
def storeAt (i : V) : Panel Q K V := .inr (.inr (.inr i))

def lamp (b : Bool) : ℚ := if b then 1 else 0

def slackValue (n : ℕ) : ℚ := if n=0 then 0 else (1/2)/(1-dyad n)

def stateValue [DecidableEq Q] (v : State Q K) : Ctrl Q K → ℚ
  | .inl q => if q=v.1 then 1 else 0
  | .inr i => dyad (v.2 i)

def Machine.gain [DecidableEq K] (C : Machine Q K) (b : Q × Bool) (i : K) : ℚ :=
  if i=C.ask b.1 then (C.motion b).factor b.2 else 1

end BoundaryDomains.Controller
