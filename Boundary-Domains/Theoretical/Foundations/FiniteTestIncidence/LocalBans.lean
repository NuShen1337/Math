import Statement.Foundations.FiniteTestIncidence.LocalControl
import Theoretical.Foundations.FiniteTestIncidence.ContactLists

/-! # The prohibited sites of each trial -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable (q : Stencil V J W) (r : I → Row W) (j : J)

theorem banned (u : Trial r) (a : Node (batch q r)) :
    (setup (batch q r)).ban (liftTrial q r j u) a ↔
      ∃ x, (setup r).ban u x ∧ liftSite q r j x = a := by
  simp only [Tests.ban,setup,local_support,← all_contacts]
  constructor
  · rintro (⟨i,hi,rfl⟩|⟨p,hp,rfl⟩)
    · exact ⟨mainAxis i,Or.inl ⟨i,hi,rfl⟩,rfl⟩
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp
      exact ⟨mainPort v.1 v.2,Or.inr ⟨v,hv,rfl⟩,rfl⟩
  · rintro ⟨x,(⟨i,hi,rfl⟩|⟨v,hv,rfl⟩),rfl⟩
    · exact Or.inl ⟨i,hi,rfl⟩
    · exact Or.inr ⟨liftPort q r j v,Finset.mem_image_of_mem _ hv,rfl⟩

end BoundaryDomains.Template
