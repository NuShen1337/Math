import Theoretical.Bounds.Calibration.CalibrationPair
import Theoretical.Bounds.Incidence.StarExistence

/-! # The two visible vertices have the prescribed scalar Gram matrices -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

open Reader
variable {I L J R K : Type} {d s n m : ℕ} {F : Coeff}
  {A B C : Block ℂ d s} {P Q U : Square d} {Z : I → Block ℂ d s}
  {f g : I → Square s}

variable [Fintype J] {S : ProductList L J} {Z : Stage J → Block ℂ d s} {X : Table L s}

theorem pair_grams (hz : Box F Z) (hx : Action F S X) :
    (leftCol S Z X)ᴴ * leftCol S Z X = (Fintype.card J : ℂ) • (1 : Square s) ∧
    (rightCol S Z X)ᴴ * rightCol S Z X = ((Fintype.card J + 1 : ℕ) : ℂ) • (1 : Square s) ∧
    (leftCol S Z X)ᴴ * rightCol S Z X = bill S X := by
  have he := column_gram hz (M := uniform (Option J) X) (fun _ => hx.basis) (rules S)
  refine ⟨?_,?_,column_pair hz hx⟩
  · rw [← left_length S];exact he (.inr false)
  · rw [← right_length S];exact he (.inr true)

theorem stage_order (hz : Box F Z) : d = (Fintype.card J + 2) * s := by
  simpa [Stage,Fintype.card_option] using hz.order

end BoundaryDomains.Bounds.Panels
