import Paper.Inverse.GraphMinimum.CommonDimension

/-! # The strict endpoint of the paired list -/

noncomputable section
namespace BoundaryDomains.Minimum

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W I J K : Type} {d m n k : ℕ} {x y z s t : ℝ}
  {G : V → V → Prop} {H : W → W → Prop}

theorem meet_best [Fintype V] [Fintype W] (G : V → V → Prop) (H : W → W → Prop) :
    best .complex (meetList G H) 0 = (Fintype.card (V × W):ℝ) -
      min (strict .complex G) (strict .complex H) := by
  apply (meet_best_le G H le_rfl).antisymm
  apply le_best
  intro d hd
  rw [meet_order G H hd]
  exact sub_le_sub_left (min_le_min (optimum_le_envelope _ _ hd le_rfl)
    (optimum_le_envelope _ _ hd le_rfl)) _

end BoundaryDomains.Minimum
