import Theoretical.Bounds.Box.ReadBox
import Theoretical.Bounds.Calibration.CalibrationWrite
import Paper.Bounds.Diagram.ReadDiagram

/-! # Reading the two projections in coordinates over the given field -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

open Reader
variable {I L J R K : Type} {d s n m : ℕ} {F : Coeff}
  {A B C : Block ℂ d s} {P Q U : Square d} {Z : I → Block ℂ d s}
  {f g : I → Square s}

variable [Fintype J] {S : ProductList L J} {Z : Stage J → Block ℂ d s} {X : Table L s}

theorem calibrated_read [Nontrivial J] {T : Table (Network S) d} (h : Full (layout S) F T) :
    ∃ (m : ℕ) (Z : Stage J → Block ℂ (d * Factor.copies F) m) (X : Table L m),
      Box F Z ∧ Action F S X ∧
      amplify (Factor.copies F) (T (leftNode S)) = flat (Fintype.card J) (leftCol S Z X) ∧
      amplify (Factor.copies F) (T (rightNode S)) = flat (Fintype.card J+1) (rightCol S Z X) := by
  obtain ⟨U,hu⟩ := read_diagram h
  obtain ⟨Z,X,hz,hx,ht⟩ := repeated_tuple hu
  refine ⟨_,Z,X,hz,hx,?_,?_⟩
  · rw [← left_length S];exact ht (.inr false)
  · rw [← right_length S];exact ht (.inr true)

end BoundaryDomains.Bounds.Panels
