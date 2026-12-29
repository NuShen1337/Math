import Statement.Foundations.RealInput.BinaryDecision
import Paper.Foundations.HomInput.NamedHardness
import Paper.Foundations.AttainedScope.IntegerCompleteness

/-! # The signed integer language from the two ordinary homomorphism results -/

noncomputable section
namespace BoundaryDomains.HomInput

open Effective Flips Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {V W U : Type} {d n k : ℕ} {Y : Graph}

open Attained

theorem standard_attained (dec : RealInput.Ordinary)
    (h : OrdinaryOdd) (u : OrdinaryCycle) :
    Lists Zero integerAttained ∧
      (∀ p : ℕ → Prop, Lists Zero p → ManyOne p integerAttained) ∧
      ¬Computes Zero integerAttained ∧
      (¬∃ f : Board × ℕ → ℕ, Run Zero f ∧
        ∀ a, integerAttained a → ∃ d ≤ f a, integerReaches a d) ∧
      ∃ F : Graph → Board × ℕ, Run Zero F ∧
        (∀ X, let T := gameGraph X fiveCycle
          let c := 2^((3*(X.n*fiveCycle.n)+2)^2)
          ∃ p r b, p < c ∧ r < c ∧ b < c ∧ Pattern T p r b ∧
            F X = (compiled T p r b (2*X.n),0)) ∧
        ¬Computes Zero (fun X => integerAttained (F X)) := by
  obtain ⟨he,hh,hn,hf⟩ := integer_language dec (odd_input h) (cycle_input u)
  exact ⟨he,hh,hn,hf,integer_cycle_family (cycle_input u)⟩

end BoundaryDomains.HomInput
