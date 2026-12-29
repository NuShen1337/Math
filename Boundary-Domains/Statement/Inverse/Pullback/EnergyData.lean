import Statement.Inverse.Dimension.DimensionData

/-! # Left multiplication on the trace Hilbert space -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B C H X Y Z P Q : R}
  {a b c s x y z r : ℝ} {i j t n m : ℕ}

def energy (D : Scale R) (X : R) : ℝ := D.tr (star X*X)

def Bound (D : Scale R) (c : ℝ) (X : R) : Prop :=
  0 ≤ c ∧ ∀ Y, energy D (X*Y) ≤ c*energy D Y

variable [Algebra ℂ R]

structure Metric (D : Scale R) : Prop where
  pos : ∀ X, 0 ≤ energy D X
  adj : ∀ X, D.tr (star X) = D.tr X
  real : ∀ (s : ℝ) X, D.tr ((s : ℂ) • X) = s * D.tr X
  scalar : ∀ (s : ℝ) (X : R), star ((s : ℂ) • X) = (s : ℂ) • star X

end BoundaryDomains.Controller
