import Statement.Bounds.Continuation.StepData

/-! # Adding the time coordinate to a nonautonomous differential equation -/

noncomputable section
namespace BoundaryDomains.Bounds.Continuation

open Metric Filter Set
open scoped Topology Classical

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {f : X → X} {K : Set X} {a b t h : ℝ} {x : X}

def timed (A : ℝ → X → X) (y : ℝ × X) : ℝ × X := (1,A y.1 y.2)

end BoundaryDomains.Bounds.Continuation
