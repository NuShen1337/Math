import Theoretical.Foundations.FiniteTestIncidence.SiteLift
import Theoretical.Foundations.FiniteTestIncidence.CoreLift

/-! # Each local reader generates the same finite list of edges -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable (q : Stencil V J W) (r : I → Row W) (j : J)

theorem layout_forward (a b : Node r) (h : (setup r).layout.edge a b) :
    (setup (batch q r)).layout.edge (liftSite q r j a) (liftSite q r j b) := by
  rcases h with ⟨u,i,k,h,rfl,rfl⟩ | ⟨t,x,y,h,rfl,rfl⟩
  · exact Or.inl ⟨liftHost q r j u,i,k,h,rfl,rfl⟩
  · exact Or.inr ⟨liftHold q r j t,x,y,h,(at_reader q r j t x).symm,(at_reader q r j t y).symm⟩

theorem layout_back (a b : Node (batch q r)) (h : (setup (batch q r)).layout.edge a b) :
    ∃ j x y, (setup r).layout.edge x y ∧ liftSite q r j x = a ∧ liftSite q r j y = b := by
  rcases h with ⟨u,i,k,h,rfl,rfl⟩ | ⟨t,x,y,h,rfl,rfl⟩
  · obtain ⟨j,u,rfl⟩ := every_host q r u
    exact ⟨j,rail u i,rail u k,Or.inl ⟨u,i,k,h,rfl,rfl⟩,rfl,rfl⟩
  · obtain ⟨j,t,rfl⟩ := every_hold q r t
    exact ⟨j,_,_,Or.inr ⟨t,x,y,h,rfl,rfl⟩,(at_reader q r j t x).symm,
      (at_reader q r j t y).symm⟩

end BoundaryDomains.Template
