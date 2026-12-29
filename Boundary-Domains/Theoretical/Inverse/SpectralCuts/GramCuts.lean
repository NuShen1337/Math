import Theoretical.Inverse.SpectralCuts.TruncatedInverses
import Theoretical.Inverse.FactorNorm.ActionOrder

/-! # Support cuts for sums of squares in the original tracial ring -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ} {P Q V W X Y : R}

theorem FiniteFactor.gram_cuts (F : FiniteFactor τ) (h : X ∈ squareCone R) :
    ∃ S, IsStarProjection S ∧ X*S = X ∧ (∀ Y, X*Y = 0 → S*Y = 0) ∧
      ∀ ε : ℝ, 0 < ε → ∃ Y, IsStarProjection (Y*X) ∧ (τ S).re < (τ (Y*X)).re + ε := by
  let alg := F.leftAlgebra
  let ord := F.actionOrder
  let so := F.actionStarOrdered
  have hp : 0 ≤ X := ⟨X,h,(zero_add X).symm⟩
  exact F.positive_cuts F.norm_leftAlgebra hp

end BoundaryDomains.Tracial
