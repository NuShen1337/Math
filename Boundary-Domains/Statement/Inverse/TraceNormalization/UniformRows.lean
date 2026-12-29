import Statement.Inverse.BlockRanks.RankTower

/-! # Uniform operator bounds indexed by a matrix tower -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {D : Tower} {A B : D.Rows}

def Tower.controlled (D : Tower) (A : D.Rows) : Prop :=
  ∃ b : ℝ, ∀ i, ‖A i‖ ≤ b

end BoundaryDomains.RankRing
