import Statement.Foundations.GameCoding.QuestionCode
import Statement.Foundations.FullWindow.AllowedRows

/-! # Compact indices for the legal answers to a game -/

noncomputable section
namespace BoundaryDomains.Effective

open Saturation Finset
open scoped Classical

variable {A : Type} [Alphabet A] {X : Oracle} {m n d k : ℕ} {G : Arena m n}
variable {H : Games} {e i j : ℕ}

def Games.kept (H : Games) (e i : ℕ) : Prop :=
  0 < i ∧ ¬H.test e 0 i

def Games.width (H : Games) (e : ℕ) : ℕ :=
  H.questions e * H.answers e + 1

def Games.before (H : Games) (e i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, if H.kept e j then 1 else 0

def Games.restore (H : Games) (e i : ℕ) : ℕ :=
  (Finset.range (H.width e)).sup fun j =>
    if H.kept e j ∧ H.before e j = i then j else 0

def Games.survive (H : Games) (e : ℕ) : Prop :=
  ∀ x < H.questions e, ∃ a < H.answers e, ¬H.rejects e x x a a

end BoundaryDomains.Effective
