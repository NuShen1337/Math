import Statement.Inverse.Dimension.RankData

/-! # Orthogonal representations in either tracial model -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Tracial Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
variable {E : V → V → Prop} {w : Ultrafilter ℕ}

structure Packed (E : V → V → Prop) (X : V → R) : Prop where
  proj : ∀ i, IsStarProjection (X i)
  edge : ∀ i j, E i j → X i * X j = 0

def values [Fintype V] (t : R → ℝ) (E : V → V → Prop) : Set ℝ :=
  {x | ∃ X : V → R, Packed E X ∧ ∑ i, t (X i) = x}

end BoundaryDomains.Free
