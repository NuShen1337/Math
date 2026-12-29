import Theoretical.Bounds.Placement.PlaceCoordinate
import Paper.Bounds.EdgeCapacity.VisibleAmp
import Theoretical.Bounds.EdgeCapacity.CompressionTrace
import Paper.Bounds.Expansion.WordEncode
import Theoretical.Bounds.EdgeCapacity.CornerSetup

/-! # The coordinate subfamily realizes every finite strict score -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Panels Program
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem strict_measure [Fintype J] {S : ProductList L J} {X : Table L s} (p : ℕ)
    (hx : Action F S X) (T : Finset (Fin s)) (he : bill S X = (16 : ℂ) • gapBlock k T)
    (hs : 0 < s) (hk : 0 < k) (ht : Fintype.card J = r^2) (hr : 16*k+5 < r) :
    ∃ (d : ℕ) (P : Square d), Visible F S p (r^2) k P ∧ coordinate P ∧
      rankValue P = (1-(T.card:ℝ)/s) / ((r^2 : ℕ)+2 : ℝ) := by
  let e := Fintype.equivFin (Stage J × Fin s)
  obtain ⟨Z,hz,ha,hb,hc⟩ := place_coordinate hx T he hk ht hr e
  have hd : 0 < Fintype.card (Stage J × Fin s) := by
    rw [stage_order hz]
    positivity
  have h := realize_pair ht (by nlinarith) hd hz hx rfl rfl ha hb (coordinate_local p hc)
  refine ⟨_,_,h,lift_coordinate _ hc,?_⟩
  rw [rank_value_repeat _ (Factor.copies_pos F)]
  exact (pair_cost hz hx he ht hk).1.trans (by rw [gap_rank hs hk T])

theorem realize_strict [Fintype V] (h : Setup G b k n t) (hk : 0 < k) (p : ℕ)
    (hs : 0 < s) {Z : Cells V b k s} (hz : Admissible F Z) (T : Finset (Fin s))
    (he : defect G Z = gapBlock k T) :
    ∃ (d : ℕ) (P : Square d), Measured F G b k n t p P ∧ coordinate P ∧
      rankValue P = (1-(T.card:ℝ)/s)/(t+2 : ℝ) := by
  obtain ⟨r,hr,hl⟩ := h.square
  subst t
  obtain ⟨X,hx,hb⟩ := word_encode G n hz
  rw [he] at hb
  exact strict_measure p hx T hb hs hk h.size hl

end BoundaryDomains.Bounds.Capacity
