import Theoretical.Bounds.Expansion.EnergyExpansion
import Theoretical.Bounds.Letters.ChooseLetters

/-! # Encoding any assignment with the same physical order -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

open Panels Program
variable {H O : Type} {D : Table H s}

theorem word_encode [Fintype V] (G : V → V → Prop) (n : ℕ) {Z : Cells V b k s}
    (h : Admissible F Z) :
    ∃ X : Table (Symbol (Letter V b k)) s, Action F (listFor G b k n) X ∧
      bill (listFor G b k n) X = (16 : ℂ) • defect G Z := by
  obtain ⟨D,hd,rfl⟩ := choose_letters h
  have ha := eval_action hd (outputs G b k n)
  exact ⟨evaluate D,ha,energy_expansion (n := n) (G := G) ha⟩

end BoundaryDomains.Bounds.Capacity
