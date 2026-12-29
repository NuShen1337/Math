import Theoretical.Foundations.FiniteTestPatterns.SelectedValue

/-! # Removing the two sign variables preserves the coefficient field and order -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable (q : Stencil V J W) (L : I → Expr W)

variable (c : J → Option I)

theorem selected_model (h : HasModel F (family (q.switched c) (gated L)) d) :
    HasModel F (requested q L c) d := by
  obtain ⟨X,hx,he⟩ := h
  refine ⟨X ∘ Sum.inl,fun i => hx _,fun j => ?_⟩
  rw [← ring_eval]
  exact active_satisfied q L c X (fun a => (ring_eval X _).trans (he a)) j

end BoundaryDomains.Template
