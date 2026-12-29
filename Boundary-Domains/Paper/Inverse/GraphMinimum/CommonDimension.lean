import Theoretical.Inverse.GraphMinimum.CommonRepeat
import Paper.Inverse.GraphMinimum.MeetScore

/-! # Upper bound on the infimum of the list cost for a fixed tolerance -/

noncomputable section
namespace BoundaryDomains.Minimum

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W I J K : Type} {d m n k : ℕ} {x y z s t : ℝ}
  {G : V → V → Prop} {H : W → W → Prop}

theorem meet_best_le [Fintype V] [Fintype W] (G : V → V → Prop) (H : W → W → Prop)
    (hz : 0 ≤ z) :
    best .complex (meetList G H) z ≤ (Fintype.card (V × W):ℝ) -
      min (envelope .complex G z) (envelope .complex H z) := by
  by_contra! h
  rw [sub_lt_comm] at h
  obtain ⟨x,hx,hy⟩ := exists_between h
  obtain ⟨d,hd,he⟩ := common_order hz (lt_min_iff.mp hy).1 (lt_min_iff.mp hy).2
  have hr := (best_le .complex (meetList G H) _ hd).trans (meet_write G H hd hz)
  linarith

end BoundaryDomains.Minimum
