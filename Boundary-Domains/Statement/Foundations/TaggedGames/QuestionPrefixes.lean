import Statement.Foundations.GameAlgorithms.QuestionDistributions

/-! # Padded questions in the two branches of the decider -/

noncomputable section
namespace BoundaryDomains.Effective

open Saturation Finset
open scoped Classical

variable {m n a b p q r : ℕ} {G : Arena m n} {U : Arena a p} {V : Arena b q}

/-- Pseudocode 6 after the cutoff in Claim 6.3. A question consists of
a tag, a prefix and a suffix ignored by the chosen decider. For equal tags
we use its action on the branch answers and the nontrivial-pair test
(Definition 2.15 and lines 5 and 9 of Pseudocode 7). For unequal tags
we use only the unconditional acceptance in Pseudocode 6, line 11. -/
structure PrefixTest (G : Arena m n) (U : Arena a p) (V : Arena b q) where
  game : uniformQuestions G
  base : uniformQuestions U
  reduced : uniformQuestions V
  tag : Fin m → Fin a ⊕ Fin b
  leftCopies : ℕ
  rightCopies : ℕ
  left : Fin m ≃ Bool × Fin a × Fin leftCopies
  right : Fin m ≃ Bool × Fin b × Fin rightCopies
  zero : ∀ x i, tag x = .inl i ↔ (left x).1 = false ∧ (left x).2.1 = i
  one : ∀ x i, tag x = .inr i ↔ (right x).1 = true ∧ (right x).2.1 = i
  baseLabel : Fin p ↪ Fin n
  reducedLabel : Fin q ↪ Fin n
  routing : ∀ x y, match tag x, tag y with
    | .inl i, .inl j =>
      (∀ u v, G.bad x y (baseLabel u) (baseLabel v) = U.bad i j u v) ∧
      ((∃ u v, G.bad x y u v = true) → ∃ a b, U.bad i j a b = true)
    | .inr i, .inr j =>
      (∀ u v, G.bad x y (reducedLabel u) (reducedLabel v) = V.bad i j u v) ∧
      ((∃ u v, G.bad x y u v = true) → ∃ a b, V.bad i j a b = true)
    | _, _ => ∀ u v, G.bad x y u v = false

end BoundaryDomains.Effective
