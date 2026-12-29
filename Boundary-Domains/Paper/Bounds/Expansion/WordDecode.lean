import Theoretical.Bounds.Expansion.EnergyExpansion
import Theoretical.Bounds.Letters.ChooseLetters

/-! # Every field solution of the product list recovers an admissible assignment -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

open Panels Program
variable {H O : Type} {D : Table H s}

theorem word_decode [Fintype V] {n : ℕ} {X : Table (Symbol (Letter V b k)) s}
    (h : Action F (listFor G b k n) X) :
    ∃ Z : Cells V b k s, Admissible F Z ∧ (∀ i j, Entries F (Z i j)) ∧
      bill (listFor G b k n) X = (16 : ℂ) • defect G Z := by
  have hp := plain_feasible (A := outputs G b k n) h
  exact ⟨cells (plain X),cells_admissible hp,cells_entries hp,energy_expansion h⟩

end BoundaryDomains.Bounds.Capacity
