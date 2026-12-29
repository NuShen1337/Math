import Statement.Inverse.Separable.CountableCore

/-! # Trace closure and continuous projection scales -/

noncomputable section
namespace BoundaryDomains.Tracial

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {R : Type} [Ring R] [StarRing R] {τ : R → ℂ}
  {X Y Z : R} {x y z : ℝ} {S : Set R}

def Nearby (τ : R → ℂ) (S : Set R) (X : R) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Y ∈ S, lengthTwo τ (X-Y) < ε

def ScalarDense [Algebra ℂ R] (τ : R → ℂ) (S : Set R) : Prop :=
  ∀ z : ℂ, Nearby τ S (algebraMap ℂ R z)

def TraceDense (τ : R → ℂ) (S : Set R) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ P, Nearby τ S P ∧ star P=P ∧ P*P=P ∧ τ P=t

end BoundaryDomains.Tracial
