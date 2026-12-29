import Theoretical.Foundations.FiniteTestPatterns.PickRing
import Theoretical.Foundations.FiniteDecision.SignalScalar

/-! # Extending a complex matrix solution by positive and negative identities -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable (q : Stencil V J W) (L : I → Expr W)

variable (c : J → Option I)

theorem sign_unitary (b : Bool) : (pin b:ℂ) ∈ unitary ℂ := by
  change star (pin b:ℂ) * (pin b:ℂ) = 1 ∧ (pin b:ℂ) * star (pin b:ℂ) = 1
  cases b <;> norm_num [pin]

theorem gate_solution (h : HasModel .complex (requested q L c) d) :
    HasModel .complex (family (q.switched c) (gated L)) d := by
  obtain ⟨X,hx,he⟩ := h
  let Z := joined X (fun b => algebraMap ℂ (Square d) (pin b:ℂ))
  refine ⟨Z,?_,?_⟩
  · rintro (a|b)
    · exact hx a
    · exact ⟨embed_unitary (sign_unitary b),fun _ _ => trivial⟩
  · intro a
    rw [← ring_eval]
    exact activate_all q L c Z (fun _ => rfl)
      (fun j => (ring_eval X _).trans (he j)) a

end BoundaryDomains.Template
