import Theoretical.Bounds.Incidence.StarRestriction

/-! # Full height makes the last incidence equation an identity of matrices -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

open Reader
variable {I L J R K : Type} {d s n m : ℕ} {F : Coeff}
  {A B C : Block ℂ d s} {P Q U : Square d} {Z : I → Block ℂ d s}
  {f g : I → Square s}

variable {S : Script I L K} {M : Meters I L s} {Z : Option I → Block ℂ d s}
  {T : Table K d} [Fintype I]

theorem read_extra (hz : Box F Z) (hm : ∀ a l, M a l ∈ unitary (Square s))
    (h : Display (diagram S) F s (plane ∘ Z) T (arrowTable Z M)) : obeys S M := by
  intro r j he
  let C := pack Z (shape S M j)
  have hc : T j * C = C := by rw [read_test hz hm h j];exact flat_left (active_count S j) (column_gram hz hm S j)
  have hx := displayed_sign hz hm h r false j (Or.inr ⟨rfl,he⟩)
  have hy := congrArg (fun A => A*C) hx
  simp only [Matrix.mul_assoc,hc] at hy
  simpa only [C,hz.coord,Reader.flip,Bool.false_eq_true,ite_false] using hy

end BoundaryDomains.Bounds.Panels
