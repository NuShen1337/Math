import Theoretical.Foundations.FiniteTestPatterns.SelectedValue
import Paper.Foundations.FiniteDecision.InvSound

/-! # Removing the two sign variables in the fixed tracial quotient -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable (q : Stencil V J W) (L : I → Expr W)

variable (c : J → Option I)

theorem selected_trace (w : Ultrafilter ℕ) (X : V ⊕ Bool → Tracial.Product w)
    (h : ∀ a, Tracial.polynomial X (family (q.switched c) (gated L) a) = 0)
    (j : J) : Tracial.polynomial (X ∘ Sum.inl) (requested q L c j) = 0 := by
  rw [← trace_ring]
  exact active_satisfied q L c X (fun a => (trace_ring X _).trans (h a)) j

end BoundaryDomains.Template
