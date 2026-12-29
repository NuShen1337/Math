import Theoretical.Inverse.RectangularPins.PinTolerance
import Theoretical.Inverse.RectangularPins.PinSource
import Theoretical.Inverse.RectangularPins.PinCost

/-! # Support trace bounds at every positive matrix order -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Filter Topology Finset Program Tracial
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R V : Type} {d k l u : ℕ}

theorem residual_distance [Fintype I] [Fintype J] {s ε : ℝ}
    (hd : 0 < d) (hk : 0 < k)
    (hl : s-ε < (l:ℝ)/k) (hu : (u:ℝ)/k < s+ε)
    (p : Pin I J (Square d) k l u) (Z : Grid I J d) :
    |((flat Z).rank:ℝ)/d - s| <
      ε + ((p.lowerLoss Z:ℝ) + p.upperLoss Z)/d + ((p.lowCost:ℝ) + p.highCost)/(k*d) := by
  obtain ⟨ha,hb⟩ := rectangular_cost p Z
  exact pin_distance hd hk hl hu ha hb

theorem total_distance [Fintype I] [Fintype J] {s ε : ℝ}
    (hd : 0 < d) (hk : 0 < k)
    (hl : s-ε < (l:ℝ)/k) (hu : (u:ℝ)/k < s+ε)
    (p : Pin I J (Square d) k l u) (Z : Grid I J d) :
    |((flat Z).rank:ℝ)/d - s| <
      ε + ((p.lowerLoss Z + p.upperLoss Z + p.lowCost + p.highCost:ℕ):ℝ)/d := by
  have h := residual_distance hd hk hl hu p Z
  rw [add_assoc] at h
  exact h.trans_le (add_le_add le_rfl (pin_cost_bound hd hk))

end BoundaryDomains.RankRing
