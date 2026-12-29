import Paper.Inverse.GraphMinimum.LimitUpper
import Paper.Inverse.GraphMinimum.MeetBest

/-! # The limiting price of the paired list -/

noncomputable section
namespace BoundaryDomains.Minimum

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W I J K : Type} {d m n k : ℕ} {x y z s t : ℝ}
  {G : V → V → Prop} {H : W → W → Prop}

theorem meet_limit [Fintype V] [Fintype W] (G : V → V → Prop) (H : W → W → Prop) :
    limiting .complex (meetList G H) = (Fintype.card (V × W):ℝ) -
      min (soft .complex G) (soft .complex H) := by
  apply le_antisymm
  · apply limiting_le
    intro t ht
    exact (meet_best_le G H ht.le).trans (sub_le_sub_left (min_le_min
      (soft_le_envelope _ _ ht) (soft_le_envelope _ _ ht)) _)
  · rw [sub_le_comm]
    exact le_min
      (vanishing_errors G _ _ _ (leakage V W) (distortion_nonneg W)
        (fun _ hd _ hz hu => (meet_read G H hd hz hu).1))
      (vanishing_errors H _ _ _ (leakage W V) (distortion_nonneg V)
        (fun _ hd _ hz hu => (meet_read G H hd hz hu).2))

end BoundaryDomains.Minimum
