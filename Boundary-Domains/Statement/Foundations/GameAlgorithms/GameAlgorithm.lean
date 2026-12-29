import Statement.Foundations.GameCoding.GameStreams

/-! # Algorithms for the finite verifier on its actual questions and answers -/

noncomputable section
namespace BoundaryDomains.Effective

open Finset Filter Topology
open scoped Classical ComplexOrder

open Saturation

variable {H : Games}

/-- The rational probabilities are given by a numerator and a denominator
minus one. The rules only prescribe values at genuine inputs to the verifier.
A zero output of the last function denotes rejection. -/
def GameAlgorithm (H : Games) : Prop :=
  Computable H.questions ∧ Computable H.answers ∧
  (∃ a b : ℕ × ℕ × ℕ → ℕ, Computable a ∧ Computable b ∧
    ∀ e (i j : Fin (H.questions e)),
      (H.arena e).weight i j = (a (e,i,j) : ℚ) / (b (e,i,j) + 1 : ℚ)) ∧
  ∃ c : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ, Computable c ∧
    ∀ e (i j : Fin (H.questions e)) (u v : Fin (H.answers e)),
      (H.arena e).bad i j u v = true ↔ c (e,i,j,u,v) = 0

end BoundaryDomains.Effective
