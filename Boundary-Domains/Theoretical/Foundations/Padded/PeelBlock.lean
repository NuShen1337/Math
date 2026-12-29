import Theoretical.Foundations.Padded.PeelRadius
import Theoretical.Foundations.Corners.JoinTables
import Theoretical.Foundations.Corners.CornerRead

/-! # Deleting one padding vertex and passing to its orthogonal complement -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

theorem mask_entry [DecidableEq I] {G : SimpleGraph I} {M : Table I d}
    (h : Fits .complex G.Adj z M) (hz : 0 ≤ z) (i : I) :
    Fits .complex G.Adj z (fun j => if j = i then 0 else M j) := by
  refine ⟨fun j => ?_,fun _ _ _ => trivial,fun j k e => ?_⟩
  · split
    · exact projection_zero _
    · exact h.proj _
  · split
    · simpa using hz
    split
    · simpa using hz
    · exact h.edge _ _ e

theorem remove_one {M : Table (V ⊕ W) d}
    (h : Fits .complex (graphJoin X (⊤ : SimpleGraph W)).Adj z M)
    (hz : 0 ≤ z) (hu : z < 1) (j : W) :
    ∃ N : Table (V ⊕ W) (1-M (.inr j)).rank,
      Fits .complex (graphJoin X (⊤ : SimpleGraph W)).Adj (z/(1-z)) N ∧
      ∀ i, i ≠ .inr j → (N i).rank = (M i).rank := by
  have hw := Residual.complement (h.proj (.inr j))
  have hm := mask_entry h hz (.inr j)
  have hc : ∀ i, ‖(1-(1-M (.inr j))) * (if i = .inr j then 0 else M i)‖ ≤ z := by
    intro i
    rw [sub_sub_cancel]
    split
    · simpa using hz
    · rename_i hi
      apply h.edge
      cases i with
      | inl v => exact (join_cross v j).symm
      | inr w =>
        rw [join_right,SimpleGraph.top_adj]
        exact fun e => hi (by rw [e])
  obtain ⟨N,hn,hr⟩ := corner_compression hw hm hc hu
  rw [next_window hz hu] at hn
  refine ⟨N,hn,fun i hi => ?_⟩
  simpa only [hi,↓reduceIte] using hr i

end BoundaryDomains.Saturation
