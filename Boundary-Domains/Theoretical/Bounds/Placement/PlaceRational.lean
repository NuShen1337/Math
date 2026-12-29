import Theoretical.Bounds.Placement.CapitalFrame

/-! # A rational pair with the selected denominator in its normalized compression -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Panels Program
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem place_rational [Fintype J] {S : ProductList L J} {X : Table L s}
    (hx : Action .rational S X) (he : bill S X = (16 : ℂ) • M)
    (hl : localized p (shrink k M)) (hk : 0 < k) (ht : Fintype.card J = r^2)
    (hr : 0 < r) (e : Stage J × Fin s ≃ Fin d) :
    ∃ Z : Stage J → Block ℂ d s, Box .rational Z ∧
      coordinate (flat (r^2) (leftCol S Z X)) ∧
      Entries .rational (flat (r^2+1) (rightCol S Z X)) ∧
      localized p (compress (r^2) k (flat (r^2) (leftCol S Z X))
        (flat (r^2+1) (rightCol S Z X))) := by
  obtain ⟨Z,hz,hu⟩ := rational_frame e none ht hx
  refine ⟨Z,hz,?_,flat_field (written_entries hz hx).2 _,?_⟩
  · rw [hu];exact first_coordinate e _ hr
  · rw [compression_gram (by positivity) hk ((column_pair hz hx).trans he),hu,square_column hr]
    exact local_axis e _ hl.square

end BoundaryDomains.Bounds.Capacity
