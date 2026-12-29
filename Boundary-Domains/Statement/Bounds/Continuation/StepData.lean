import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Floor.Ring

/-! # Concatenation of equal length time intervals -/

noncomputable section
namespace BoundaryDomains.Bounds.Continuation

open Metric Filter Set
open scoped Topology Classical

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {f : X → X} {K : Set X} {a b t h : ℝ} {x : X}

def index (h t : ℝ) : ℕ := ⌊t/h⌋₊

def walk (h : ℝ) (β : ℕ → ℝ → X) (t : ℝ) :=
  β (index h t) (t - (index h t:ℝ)*h)

end BoundaryDomains.Bounds.Continuation
