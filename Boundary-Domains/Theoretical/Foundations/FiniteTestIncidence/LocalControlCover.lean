import Statement.Foundations.FiniteTestIncidence.LocalSharp
import Theoretical.Foundations.FiniteTestIncidence.ControlPieces

/-! # Coverage and vertex names at arbitrary weights -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable (q : Stencil V J W) (r : I → Row W) (j : J)

variable [Fintype J] [Fintype I]

theorem every_vertex (x : GlobalGraph (batch q r)) :
    ∃ j w a, location q r j w a = x := by
  rcases x with ⟨w,v⟩|⟨⟨j,i⟩,a⟩
  · obtain ⟨j,y,rfl⟩ := every_single q r v
    exact ⟨j,w,.inl y,rfl⟩
  · exact ⟨j,⟨0,by unfold primaryWeight; positivity⟩,.inr (i,a),rfl⟩

theorem named_location (w : Fin (primaryWeight (J × I))) (x : Address r) :
    globalName (batch q r) (location q r j w x) = liftName q r j (localName r x) := by
  rcases x with a|⟨i,b⟩
  · exact congrArg Sum.inl (local_occurrence q r j a)
  · rfl

end BoundaryDomains.Template
