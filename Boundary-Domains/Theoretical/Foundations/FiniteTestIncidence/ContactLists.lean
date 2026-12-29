import Theoretical.Foundations.FiniteTestIncidence.ContactSteps

/-! # The entire port set is the image of a constant finite set -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable (q : Stencil V J W) (r : I → Row W) (j : J)

theorem all_steps (i : I) :
    (Finset.univ.biUnion (stepPorts r i)).image (liftPort q r j) =
      Finset.univ.biUnion (stepPorts (batch q r) (j,i)) := by
  ext p
  simp only [Finset.biUnion_image,Finset.mem_biUnion,Finset.mem_univ,true_and,step_image]
  constructor
  · rintro ⟨a,h⟩
    exact ⟨_,h⟩
  · rintro ⟨b,h⟩
    obtain ⟨a,rfl⟩ := (steps (r i) (q.wire j)).surjective b
    exact ⟨a,h⟩

theorem all_ends (i : I) :
    (Finset.univ.biUnion (endPorts r i)).image (liftPort q r j) =
      Finset.univ.biUnion (endPorts (batch q r) (j,i)) := by
  rw [Finset.biUnion_image]
  exact Finset.biUnion_congr rfl fun a _ => end_image q r j i a

theorem all_contacts (u : Trial r) :
    (contactsAt r u).image (liftPort q r j) = contactsAt (batch q r) (liftTrial q r j u) := by
  rcases u with a|x|⟨i,b⟩
  · ext p
    simp only [contactsAt,liftTrial,Finset.mem_image,exists_exists_and_eq_and]
    rfl
  · exact ports_image q r j x
  · cases b
    · convert all_steps q r j i using 1 <;> ext p <;> simp only [contactsAt,liftTrial,Finset.mem_image,Finset.mem_biUnion]
    · convert all_ends q r j i using 1 <;> ext p <;> simp only [contactsAt,liftTrial,Finset.mem_image,Finset.mem_biUnion]

end BoundaryDomains.Template
