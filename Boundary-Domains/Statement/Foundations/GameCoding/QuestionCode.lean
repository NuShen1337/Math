import Statement.Foundations.GameCoding.GameGraphCode

/-! # A computable name for each member of the supplied partition -/

noncomputable section
namespace BoundaryDomains.Effective

open Saturation
open scoped Classical

variable {A B : Type} [Alphabet A] [Alphabet B] {X : Oracle}
  {V : Type} {m n d k : ℕ} {T : Graph} {G : Arena m n}

def Games.clique (H : Games) (z : ℕ × ℕ) : ℕ :=
  if z.2 = 0 then 0 else H.q z.1 z.2 + 1

def Numbering (F : Samples) (c : ℕ × ℕ → ℕ) : Prop :=
  ∀ e, (∀ i < (F.table e).n, c (e,i) < F.m e) ∧
    (∀ a < F.m e, ∃ i < (F.table e).n, c (e,i) = a) ∧
    ∀ i < (F.table e).n, ∀ j < (F.table e).n,
      i ≠ j → c (e,i) = c (e,j) → (F.table e).edge i j

end BoundaryDomains.Effective
