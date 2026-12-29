import Statement.Inverse.TraceMetric.TraceDistance

/-! # Convergence in the trace metric -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

variable {R : Type} [Ring R] [StarRing R]

def LimitTwo (τ : R → ℂ) (X : ℕ → R) (A : R) : Prop :=
  Tendsto (fun n => lengthTwo τ (X n - A)) atTop (𝓝 0)

end BoundaryDomains.Tracial
