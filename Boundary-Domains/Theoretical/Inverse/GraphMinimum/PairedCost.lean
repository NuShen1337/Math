import Theoretical.Inverse.GraphMinimum.MapEdges

/-! # The three independent terms in the cost of an assignment -/

noncomputable section
namespace BoundaryDomains.Minimum

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W I J K : Type} {d m n k : ℕ} {x y z s t : ℝ}
  {G : V → V → Prop} {H : W → W → Prop}

theorem paired_cost [Fintype I] (E F : I → I → Prop) (T : Table (I × Bool) d) (hz : 0 ≤ z) :
    numerator (paired E F) z T =
      rent (direct T) z + (edgeFees E (direct T) z + edgeFees F (reflected T) z) := by
  simp only [numerator,PairTest,Fintype.sum_sum_type,Fintype.sum_prod_type,
    paired,deficit_eval,two_edges_eval _ _ _ _ _ hz,Bool.false_eq_true,↓reduceIte,rent,edgeFees]

end BoundaryDomains.Minimum
