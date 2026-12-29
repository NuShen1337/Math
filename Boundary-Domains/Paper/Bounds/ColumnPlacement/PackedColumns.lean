import Theoretical.Bounds.ColumnPlacement.SlotFill
import Theoretical.Bounds.ColumnPlacement.AmplifiedPlaces

/-! # Filling the slots of any packing over a prescribed field -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

theorem packed_columns [Fintype V] {P : Table V d} (hp : Fits F G r P)
    (hd : 0 < d) (hb : 0 < b) (hk : 0 < k) :
    ∃ (s : ℕ) (T : Finset (Fin s)) (Z : Cells V b k s), 0 < s ∧ d ∣ s ∧
      (T.card : ℝ)/s = min 1 (score P / ((k : ℝ)/b)) ∧ Admissible F Z ∧
      0 ≤ defect G Z - gapBlock k T ∧ defect G Z - gapBlock k T ≤
        ((Fintype.card (Edge G) : ℝ)*b^2*k^2*r^2) • (1 : Square s) := by
  obtain ⟨s,R,m,W,T,hs,hds,hR,hf,hw,hv,ht,⟨a⟩⟩ := amplified_places hp hd hb hk
  exact ⟨s,T,placed W a,hs,hds,ht,slot_fill hR hf hw hv a⟩

end BoundaryDomains.Bounds.Capacity
