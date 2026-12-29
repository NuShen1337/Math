import Statement.Foundations.GameCoding.GameStreams

/-! # Effective expansion of finite games -/

noncomputable section
namespace BoundaryDomains.Effective

open Saturation
open scoped Classical

variable {A B : Type} [Alphabet A] [Alphabet B] {X : Oracle}
  {V : Type} {m n d k : ℕ} {T : Graph} {G : Arena m n}

structure PrintedGames (H : Games) : Prop where
  questions : Run Zero H.questions
  answers : Run Zero H.answers
  weight : Run Zero (fun r : ℕ × ℕ × ℕ => H.weight r.1 r.2.1 r.2.2)
  bad : Computes Zero (fun r : ℕ × ℕ × ℕ × ℕ × ℕ =>
    H.bad r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2)

end BoundaryDomains.Effective
