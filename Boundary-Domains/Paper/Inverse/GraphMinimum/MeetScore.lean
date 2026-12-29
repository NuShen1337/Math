import Paper.Inverse.GraphMinimum.PairedReader
import Paper.Inverse.GraphMinimum.PairedWriter

/-! # An exact formula for the rank price in each order -/

noncomputable section
namespace BoundaryDomains.Minimum

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W I J K : Type} {d m n k : ℕ} {x y z s t : ℝ}
  {G : V → V → Prop} {H : W → W → Prop}

theorem meet_order [Fintype V] [Fintype W] (G : V → V → Prop) (H : W → W → Prop)
    (hd : 0 < d) :
    price .complex (meetList G H) d 0 = (Fintype.card (V × W):ℝ) -
      min (optimum .complex G d 0) (optimum .complex H d 0) := by
  apply (meet_write G H hd le_rfl).antisymm
  rw [sub_le_comm]
  have h := meet_read G H hd (le_refl 0) (by norm_num)
  simp only [mul_zero,add_zero] at h
  exact le_min h.1 h.2

end BoundaryDomains.Minimum
