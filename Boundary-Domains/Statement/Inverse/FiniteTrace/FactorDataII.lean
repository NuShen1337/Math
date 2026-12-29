import Statement.Inverse.Construction.BoundedData
import Mathlib.Algebra.Star.StarProjection

/-! # Finite factors in the tracial representation -/

noncomputable section
namespace BoundaryDomains.Tracial

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V J I : Type} {w : Ultrafilter ℕ} {d k m n : ℕ}
  {A B C : SeqMat} {x y z : ℝ}

variable {R : Type} [Ring R] [StarRing R]

def squareTwo (τ : R → ℂ) (X : R) : ℝ := (τ (star X * X)).re

def InBall (τ : R → ℂ) (X : R) : Prop :=
  ∀ Y, squareTwo τ (X*Y) ≤ squareTwo τ Y

def TwoCauchy (τ : R → ℂ) (X : ℕ → R) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N, squareTwo τ (X i-X j) < ε

def TwoComplete (τ : R → ℂ) : Prop :=
  ∀ X : ℕ → R, (∀ i, InBall τ (X i)) → TwoCauchy τ X →
    ∃ Y, InBall τ Y ∧ Tendsto (fun i => squareTwo τ (X i-Y)) atTop (𝓝 0)

def TwoSeparable (τ : R → ℂ) : Prop :=
  ∃ X : ℕ → R, (∀ i, InBall τ (X i)) ∧
    ∀ Y, InBall τ Y → ∀ ε : ℝ, 0 < ε → ∃ i, squareTwo τ (Y-X i) < ε

/-- The intrinsic tracial description uses the left action on L². Its unit
ball is complete for the trace metric. In the factor case arbitrarily small positive
projection traces specify type II₁. The full trace interval is proved in TraceRange. -/
structure FiniteFactor [Algebra ℂ R] (τ : R → ℂ) : Prop where
  scalarStar : ∀ z : ℂ, star (algebraMap ℂ R z) = algebraMap ℂ R (star z)
  normalized : ∀ z : ℂ, τ (algebraMap ℂ R z) = z
  additive : ∀ X Y, τ (X+Y) = τ X + τ Y
  linear : ∀ (z : ℂ) X, τ (z • X) = z * τ X
  adjoint : ∀ X, τ (star X) = star (τ X)
  cyclic : ∀ X Y, τ (X*Y) = τ (Y*X)
  nonneg : ∀ X, 0 ≤ squareTwo τ X
  faithful : ∀ X, squareTwo τ X = 0 ↔ X = 0
  boundedLeft : ∀ X, ∃ C : ℝ, ∀ Y, squareTwo τ (X*Y) ≤ C * squareTwo τ Y
  complete : TwoComplete τ
  center : ∀ X, (∀ Y, X*Y = Y*X) → X = algebraMap ℂ R (τ X)
  small : ∀ ε : ℝ, 0 < ε → ∃ P, IsStarProjection P ∧ 0 < (τ P).re ∧ (τ P).re < ε

end BoundaryDomains.Tracial
