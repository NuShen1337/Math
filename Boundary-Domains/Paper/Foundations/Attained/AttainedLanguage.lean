import Statement.Foundations.RealInput.BinaryDecision
import Paper.Foundations.Attained.HomReduction
import Statement.Foundations.Attained.OddHypotheses
import Paper.Foundations.Attained.FiniteEnumeration

/-! # Volume I, Theorem 5.1. RE-completeness and the five-cycle subfamily -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem odd_hardness
    (odd : OddHardness)
    (p : ℕ → Prop) (hp : Lists Zero p) : ManyOne p attained := by
  obtain ⟨g,hg,he⟩ := odd p hp
  obtain ⟨f,hf,hs⟩ := reduce_maps oddThree
  exact ⟨_,hf.comp hg,fun n => (he n).trans (hs _)⟩

theorem cycle_family (cycle : CycleUndecidable) :
    ∃ f : Graph → Board, Run Zero f ∧
      (∀ X, ∃ p r b, Pattern (gameGraph X fiveCycle) p r b ∧
        f X = compiled (gameGraph X fiveCycle) p r b (2*X.n)) ∧
      ¬Computes Zero (fun X => attained (f X)) := by
  obtain ⟨f,hf,hp,he⟩ := hom_reduction fiveCycle
  exact ⟨f,hf,hp,fun h => cycle (h.ext fun X => (he X).symm)⟩

theorem attained_language (dec : RealInput.Ordinary)
    (odd : OddHardness)
    (cycle : CycleUndecidable) :
    Lists Zero attained ∧ (∀ p : ℕ → Prop, Lists Zero p → ManyOne p attained) ∧
      ¬Computes Zero attained ∧
      ¬∃ f : Board → ℕ, Run Zero f ∧ ∀ a, attained a → ∃ d ≤ f a, reaches a d := by
  obtain ⟨g,hg,_,hn⟩ := cycle_family cycle
  have h : ¬Computes Zero attained := fun he => hn (he.comp hg)
  exact ⟨enumerable dec,odd_hardness odd,h,fun ⟨_,hf,hb⟩ => h (bounded_decider dec hf hb)⟩

end BoundaryDomains.Attained
