import Statement.Inverse.RectangularPins.TestEntries

/-! # Each block entry contributes its rank exactly once -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Filter Topology Finset Program Tracial
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R V : Type} {d k l u : ℕ}

variable [Fintype I] [Fintype J]

theorem sum_pin_rows (A : Grid J J d) (B : Grid I J d)
    (C : Grid (Fin l) (Fin l) d) (D : Grid (J × Fin k) (Fin l) d)
    (E : Grid (J × Fin k) (J × Fin k) d) :
    ∑ i, (pinRows A B C D E i).rank =
      entryCost A + entryCost B + (entryCost C + entryCost D) + entryCost E := by
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,pinRows,entryCost,add_assoc]

theorem sum_pin_cost (p : Pin I J (Square d) k l u) (Z : Grid I J d) :
    ∑ i, (p.residuals Z i).rank = p.lowerLoss Z + p.upperLoss Z + p.lowCost + p.highCost := by
  rw [Pin.residuals,sum_pin_rows]
  rfl

end BoundaryDomains.RankRing
