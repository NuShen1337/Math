import Paper.Foundations.RealInput.OrdinaryDecision
import Theoretical.Foundations.FiniteTest.EncodeOrder

/-! # The decision procedure at every explicit finite order and tolerance -/

noncomputable section
namespace BoundaryDomains.RealInput

open EtrInput Effective FiniteTest
open scoped Classical

variable {A : Type} [Primcodable A]

theorem finite_order (h : Ordinary) : Computes Zero query :=
  query_decidable (real_decision h)

end BoundaryDomains.RealInput
