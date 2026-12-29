import Statement.Foundations.Saturation.ArenaStrategy
import Statement.Foundations.Busy.ProgramGraphs

/-! # Finite game data indexed by the input program -/

noncomputable section
namespace BoundaryDomains.Effective

open Saturation
open scoped Classical

variable {A B : Type} [Alphabet A] [Alphabet B] {X : Oracle}
  {V : Type} {m n d k : ℕ} {T : Graph} {G : Arena m n}

structure Games where
  questions : ℕ → ℕ
  answers : ℕ → ℕ
  arena : ∀ e, Arena (questions e) (answers e)

def Games.weight (H : Games) (e i j : ℕ) : ℚ :=
  if hi : i < H.questions e then
    if hj : j < H.questions e then (H.arena e).weight ⟨i,hi⟩ ⟨j,hj⟩ else 0
  else 0

def Games.bad (H : Games) (e i j a b : ℕ) : Prop :=
  ∃ hi : i < H.questions e, ∃ hj : j < H.questions e,
    ∃ ha : a < H.answers e, ∃ hb : b < H.answers e,
      (H.arena e).bad ⟨i,hi⟩ ⟨j,hj⟩ ⟨a,ha⟩ ⟨b,hb⟩ = true

def Games.rejects (H : Games) (e i j a b : ℕ) : Prop :=
  0 < H.weight e i j ∧ H.bad e i j a b

/-- The question lists of the two players are disjoint, even when the original
question strings agree. -/
def separate (G : Arena m n) : Prop :=
  ∃ left : Fin m → Bool, ∀ x y, 0 < G.weight x y → left x = true ∧ left y = false

end BoundaryDomains.Effective
