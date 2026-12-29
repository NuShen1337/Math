import Statement.Inverse.TraceMetric.TraceDistance

/-! # The operator norm of left multiplication -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

variable {R : Type} [Ring R] [StarRing R]

def leftNorm (τ : R → ℂ) (X : R) : ℝ :=
  sSup (Set.range fun Y : R => lengthTwo τ (X*Y) / lengthTwo τ Y)

end BoundaryDomains.Tracial
