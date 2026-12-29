import Statement.Foundations.GameCoding.GameStreams

/-! # Sampling a verifier and changing its input code -/

noncomputable section
namespace BoundaryDomains.Effective

open Saturation Finset
open scoped Classical Matrix

variable {m n : ℕ} {H : Games}

def Games.reindex (H : Games) (b : ℕ → ℕ) : Games where
  questions e := H.questions (b e)
  answers e := H.answers (b e)
  arena e := H.arena (b e)

/-- A total verifier on the valid question and answer strings. -/
def ruleAlgorithm (H : Games) : Prop :=
  Computable H.questions ∧ Computable H.answers ∧
  ∃ c : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ, Computable c ∧
    ∀ e (i j : Fin (H.questions e)) (u v : Fin (H.answers e)),
      (H.arena e).bad i j u v = true ↔ c (e,i,j,u,v) = 0

/-- Count random tapes leading to a prescribed pair of questions. -/
def drawCount (draws : ℕ → ℕ) (sample : ℕ × ℕ → ℕ × ℕ) (w : ℕ × ℕ × ℕ) : ℕ :=
  ∑ k ∈ range (draws w.1), if sample (w.1,k) = w.2 then 1 else 0

/-- A bounded random tape with equiprobable choices for each input. -/
def sampledQuestions (H : Games) : Prop :=
  ∃ (draws : ℕ → ℕ) (sample : ℕ × ℕ → ℕ × ℕ),
    Computable draws ∧ Computable sample ∧ (∀ e, 0 < draws e) ∧
    ∀ e (i j : Fin (H.questions e)),
      (H.arena e).weight i j = (drawCount draws sample (e,i,j) : ℚ) / draws e

def uniformQuestions (G : Arena m n) : Prop :=
  ∀ i j, G.weight i j = 1 / ((m:ℚ) * m)

end BoundaryDomains.Effective
