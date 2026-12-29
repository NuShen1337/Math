import Theoretical.Bounds.Calibration.CalibrationWrite
import Paper.Bounds.Diagram.WriteDiagram

/-! # Writing a product list into a full configuration of the finite graph -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

open Reader
variable {I L J R K : Type} {d s n m : ℕ} {F : Coeff}
  {A B C : Block ℂ d s} {P Q U : Square d} {Z : I → Block ℂ d s}
  {f g : I → Square s}

variable [Fintype J] {S : ProductList L J} {Z : Stage J → Block ℂ d s} {X : Table L s}

theorem calibrated_write (hz : Box F Z) (hx : Action F S X) (hj : 2 ≤ Fintype.card J) :
    ∃ T : Table (Network S) (d * Factor.copies F), Full (layout S) F T ∧
      T (leftNode S) = amplify (Factor.copies F) (flat (Fintype.card J) (leftCol S Z X)) ∧
      T (rightNode S) = amplify (Factor.copies F) (flat (Fintype.card J+1) (rightCol S Z X)) := by
  have hd : 4*s ≤ d := by rw [stage_order hz];exact Nat.mul_le_mul_right s (by omega)
  have he := write_shape hz (M := uniform (Option J) X) (fun _ => hx.basis)
    (fun _ => hx.field) hx.triangles
  obtain ⟨T,ht,ht'⟩ := write_diagram he hd
  refine ⟨T,ht,?_,?_⟩
  · rw [← left_length S];exact ht' (.inr false)
  · rw [← right_length S];exact ht' (.inr true)

end BoundaryDomains.Bounds.Panels
