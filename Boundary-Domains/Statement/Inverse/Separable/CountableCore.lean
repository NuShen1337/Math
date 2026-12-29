import Statement.Inverse.TraceMetric.TraceDistance

/-! # A countable family closed under finite operations and witnesses -/

noncomputable section
namespace BoundaryDomains.Tracial

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {R : Type} [Ring R] [StarRing R] {τ : R → ℂ}
  {X Y Z : R} {x y z : ℝ} {S : Set R}

abbrev Witnesses (R : Type) := R → Bool → ℚ → R

def extensionSet (W : Witnesses R) (S : Set R) : Set R :=
  S ∪ (star '' S) ∪ (Set.image2 (· + ·) S S) ∪ (Set.image2 (· * ·) S S) ∪
    (⋃ X ∈ S, ⋃ b : Bool, Set.range (W X b))

def levels (W : Witnesses R) (S : Set R) : ℕ → Set R
  | 0 => S
  | n+1 => extensionSet W (levels W S n)

def generated (W : Witnesses R) (S : Set R) := ⋃ n, levels W S n

structure TraceCore (τ : R → ℂ) (S : Set R) : Prop where
  small : S.Countable
  adj : ∀ X ∈ S, star X ∈ S
  add : ∀ X ∈ S, ∀ Y ∈ S, X+Y ∈ S
  mul : ∀ X ∈ S, ∀ Y ∈ S, X*Y ∈ S
  test : ∀ X ∈ S, ∀ b : Bool, ∀ q : ℚ, (∃ Y, InBall τ Y ∧ (q:ℝ) < excess τ b X Y) →
    ∃ Y ∈ S, InBall τ Y ∧ (q:ℝ) < excess τ b X Y

end BoundaryDomains.Tracial
