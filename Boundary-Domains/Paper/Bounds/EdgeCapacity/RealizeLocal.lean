import Theoretical.Bounds.Placement.PlaceRational
import Paper.Bounds.EdgeCapacity.VisibleAmp
import Theoretical.Bounds.EdgeCapacity.CompressionTrace
import Paper.Bounds.Expansion.WordEncode
import Theoretical.Bounds.EdgeCapacity.CornerSetup

/-! # A rational assignment yields a configuration at the same trace cost over every field -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Panels Program
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem local_measure [Fintype J] {S : ProductList L J} {X : Table L s} (F : Coeff)
    (hx : Action .rational S X) (he : bill S X = (16 : ℂ) • M)
    (hl : localized p (shrink k M)) (hs : 0 < s) (hk : 0 < k) (ht : Fintype.card J = r^2)
    (hr : 16*k+5 < r) :
    ∃ (d : ℕ) (P : Square d), Visible F S p (r^2) k P ∧
      mass P = hsSquare M / ((((r^2 : ℕ) : ℝ)+2)*k^2) := by
  let e := Fintype.equivFin (Stage J × Fin s)
  obtain ⟨Z,hz,ha,hb,hc⟩ := place_rational hx he hl hk ht (by omega) e
  have hd : 0 < Fintype.card (Stage J × Fin s) := by
    rw [stage_order hz]
    positivity
  have h := realize_pair ht (by nlinarith) hd (rational_box hz F) (rational_action hx F)
    rfl rfl ha hb hc
  refine ⟨_,_,h,?_⟩
  rw [mass_repeat _ (Factor.copies_pos F)]
  exact (pair_cost hz hx he ht hk).2

theorem realize_local [Fintype V] (F : Coeff) (h : Setup G b k n t) (hk : 0 < k)
    (hs : 0 < s) {Z : Cells V b k s} (hz : Admissible .rational Z)
    (hl : localized p (shrink k (defect G Z))) :
    ∃ (d : ℕ) (P : Square d), Measured F G b k n t p P ∧
      mass P = hsSquare (defect G Z) / ((t+2 : ℝ)*k^2) := by
  obtain ⟨r,hr,hr'⟩ := h.square
  subst t
  obtain ⟨X,hx,he⟩ := word_encode G n hz
  exact local_measure F hx he hl hs hk h.size hr'

end BoundaryDomains.Bounds.Capacity
