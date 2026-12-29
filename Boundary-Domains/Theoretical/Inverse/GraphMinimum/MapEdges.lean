import Theoretical.Inverse.GraphMinimum.PairedTerms
import Theoretical.Foundations.Costs.CountRules

/-! # Each edge residual is charged at its original threshold -/

noncomputable section
namespace BoundaryDomains.Minimum

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W I J K : Type} {d m n k : ℕ} {x y z s t : ℝ}
  {G : V → V → Prop} {H : W → W → Prop}

theorem two_edges_eval (E : I → I → Prop) (T : Table (I × Bool) d) (side : Bool)
    (u v : I) (hz : 0 ≤ z) :
    badCount (eval T (twoEdges E side (v,u))) z =
      if E u v then badCount
        (Residual.corrected ((if side then reflected T else direct T) u) *
          Residual.corrected ((if side then reflected T else direct T) v)) z else 0 := by
  simp only [twoEdges]
  split
  · rw [eval,multiplier_eval,multiplier_eval]
  · simpa [eval] using (badCount_zero (d:=d) (by simpa using hz))

end BoundaryDomains.Minimum
