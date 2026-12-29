import Theoretical.Foundations.FiniteTestIncidence.LocalLayout
import Theoretical.Foundations.FiniteTestIncidence.LocalBans

/-! # Control edges as a union of local images -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable (q : Stencil V J W) (r : I → Row W) (j : J)

theorem control_forward (a b : Node r) (h : (setup r).control a b) :
    (setup (batch q r)).control (liftSite q r j a) (liftSite q r j b) := by
  rcases h with h|⟨u,rfl,h⟩
  · exact Or.inl (layout_forward q r j a b h)
  · exact Or.inr ⟨liftTrial q r j u,rfl,(banned q r j u _).mpr ⟨a,h,rfl⟩⟩

theorem control_back (a b : Node (batch q r)) (h : (setup (batch q r)).control a b) :
    ∃ j x y, (setup r).control x y ∧ liftSite q r j x = a ∧ liftSite q r j y = b := by
  rcases h with h|⟨u,rfl,h⟩
  · obtain ⟨j,x,y,hx,h₁,h₂⟩ := layout_back q r a b h
    exact ⟨j,x,y,Or.inl hx,h₁,h₂⟩
  · obtain ⟨j,u,rfl⟩ := every_trial q r u
    obtain ⟨x,hx,he⟩ := (banned q r j u a).mp h
    exact ⟨j,x,testSite u,Or.inr ⟨u,rfl,hx⟩,he,rfl⟩

end BoundaryDomains.Template
