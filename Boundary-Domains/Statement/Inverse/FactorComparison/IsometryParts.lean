import Statement.Inverse.TraceConvergence.TraceLimits
import Mathlib.Algebra.Star.StarProjection

/-! # Partial isometries and extension by an orthogonal piece -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

variable {R : Type} [Ring R] [StarRing R]

def PartialMap (V : R) : Prop := V * star V * V = V

def AgreesOnPart (V W : R) : Prop :=
  star W * V = star V * V ∧ W * star V = V * star V

end BoundaryDomains.Tracial
