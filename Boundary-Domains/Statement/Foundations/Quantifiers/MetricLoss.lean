import Statement.Foundations.Groups.GroupData

/-! # The log-determinant objective with pairwise midpoints -/

noncomputable section
namespace BoundaryDomains.Forms

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
open RankCost

variable {d : ℕ} {G : Type} [Group G]
variable {X : Type} [Group X] {i j : X →* G} {c : X → X →* G}
variable {ρ σ τ : G →* Sq d} {A B C : Sq d}

def midpointLoss (A B : Sq d) : ℝ :=
  logDet ((1/2 : ℂ) • (A+B)) - (logDet A + logDet B)/2

def metricLoss (A B C : Sq d) : ℝ :=
  midpointLoss A B + midpointLoss B C + midpointLoss C A

end BoundaryDomains.Forms
