import Statement.Foundations.FiniteTestIncidence.LocalControl
import Theoretical.Foundations.FiniteTestIncidence.CopyIndex
import Theoretical.Foundations.FiniteTestTemplates.PickEquation

/-! # Every shared label comes from at least one local block -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable (q : Stencil V J W) (r : I → Row W) (j : J)

theorem every_core (x : Core (batch q r)) : ∃ j y, liftCore q r j y = x := by
  rcases x with a|w|x
  · exact ⟨q.first,.inl a,rfl⟩
  · obtain ⟨j,z,rfl⟩ := q.cover w
    exact ⟨j,.inr (.inl z),rfl⟩
  · obtain ⟨j,y,rfl⟩ := every_copy q r x
    exact ⟨j,.inr (.inr y),rfl⟩

theorem every_trial (x : Trial (batch q r)) : ∃ j y, liftTrial q r j y = x := by
  rcases x with a|x|⟨⟨j,i⟩,b⟩
  · exact ⟨q.first,.inl a,rfl⟩
  · obtain ⟨j,y,rfl⟩ := every_copy q r x
    exact ⟨j,.inr (.inl y),rfl⟩
  · exact ⟨j,.inr (.inr (i,b)),rfl⟩

theorem every_hold (x : Held (batch q r)) : ∃ j y, liftHold q r j y = x := by
  rcases x with a|⟨u,b⟩
  · obtain ⟨j,a,rfl⟩ := every_core q r a
    exact ⟨j,.inl a,rfl⟩
  · obtain ⟨j,u,rfl⟩ := every_trial q r u
    exact ⟨j,.inr (u,b),rfl⟩

theorem every_host (x : Option (Trial (batch q r))) : ∃ j y, liftHost q r j y = x := by
  cases x with
  | none => exact ⟨q.first,none,rfl⟩
  | some u =>
    obtain ⟨j,u,rfl⟩ := every_trial q r u
    exact ⟨j,some u,rfl⟩

theorem every_label (x : Label (batch q r)) : ∃ j y, liftLabel q r j y = x := by
  rcases x with a|⟨u,b⟩
  · obtain ⟨j,a,rfl⟩ := every_host q r a
    exact ⟨j,.inl a,rfl⟩
  · obtain ⟨j,u,rfl⟩ := every_hold q r u
    exact ⟨j,.inr (u,b),rfl⟩

theorem every_single (x : SingleControl (batch q r)) :
    ∃ j y, liftSingle q r j y = x := by
  obtain ⟨a,b⟩ := x
  obtain ⟨j,a,rfl⟩ := every_label q r a
  exact ⟨j,(a,b),rfl⟩

end BoundaryDomains.Template
