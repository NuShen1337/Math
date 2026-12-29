import Theoretical.Bounds.Diagram.VertexPlace

/-! # Gluing the common axes without identifying auxiliary answers -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset Reader
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I R K : Type} {d s m n : ℕ} {F : Coeff}
  {P Q X Y Z U : Square d} {A B C : Block ℂ d s}

variable {D : Diagram I R K} {P : Table (Option I) d} {T : Table K d}
  {W : Link I R K → Table Vertex d}

theorem install_reader (l : Link I R K)
    (h : Linked F (Sum.elim P T (first D l)) (P (lastAxis D l)) (W l)) :
    install P T W ∘ place D l = W l := by
  funext x
  by_cases ha : x = src
  · subst x
    rw [Function.comp_apply,place_src]
    exact h.left.symm
  by_cases hb : x = dst
  · subst x
    rw [Function.comp_apply,place_dst]
    exact h.right.symm
  · simp only [Function.comp_apply,place,dite_eq_right ha,dite_eq_right hb,install,Sum.elim_inr]

end BoundaryDomains.Bounds.Panels
