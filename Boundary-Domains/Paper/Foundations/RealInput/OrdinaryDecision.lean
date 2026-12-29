import Theoretical.Foundations.RealInput.ElementaryTest

/-! # Deciding rational polynomial equations via elementary algebra -/

noncomputable section
namespace BoundaryDomains.RealInput

open EtrInput Effective FiniteTest
open scoped Classical

variable {A : Type} [Primcodable A]

theorem real_decision (h : Ordinary) : RealDecision := by
  obtain ⟨d,hd,he⟩ := h
  exact Computes.codes.mp (cleared_test d hd he)

end BoundaryDomains.RealInput
