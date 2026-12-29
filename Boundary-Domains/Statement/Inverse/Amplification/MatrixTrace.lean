import Statement.Inverse.Comparison.SupportCutData

/-! # The normalized trace on a finite amplification -/

noncomputable section
namespace BoundaryDomains.Tracial

open scoped Classical

def matrixTrace {R : Type} (τ : R → ℂ) (K : Type) [Fintype K] (X : Matrix K K R) : ℂ :=
  (Fintype.card K : ℂ)⁻¹ * ∑ i, τ (X i i)

end BoundaryDomains.Tracial
