import Statement.Foundations.GameCoding.GameStreams

/-! # Labelling a game graph by zero and the successor of the answer index -/

noncomputable section
namespace BoundaryDomains.Effective

open Saturation
open scoped Classical

variable {A B : Type} [Alphabet A] [Alphabet B] {X : Oracle}
  {V : Type} {m n d k : ℕ} {T : Graph} {G : Arena m n}

def number (m n : ℕ) : Node m n ≃ Fin (m*n+1) :=
  (Equiv.optionCongr finProdFinEquiv).trans (finSuccEquiv _).symm

def Games.samples (H : Games) : Samples where
  table e := label (H.arena e).graph (number _ _)
  m e := H.questions e + 1

def Games.q (H : Games) (e i : ℕ) := (i-1) / H.answers e

def Games.a (H : Games) (e i : ℕ) := (i-1) % H.answers e

def Games.test (H : Games) (e i j : ℕ) : Prop :=
  0 < j ∧ ((i = 0 ∧ H.rejects e (H.q e j) (H.q e j) (H.a e j) (H.a e j)) ∨
    (0 < i ∧ (H.q e i = H.q e j ∨
      H.rejects e (H.q e i) (H.q e j) (H.a e i) (H.a e j))))

def Games.edge (H : Games) (e i j : ℕ) : Prop :=
  i ≠ j ∧ (H.test e i j ∨ H.test e j i)

end BoundaryDomains.Effective
