import Statement.Inverse.Dimension.DimensionData
import Statement.Inverse.Programs.DivisionData
import Statement.Inverse.Transfer.ExpressionData

/-! # One unitary per subspace and a rational polynomial for each ordered occurrence -/

noncomputable section
namespace BoundaryDomains.Simultaneous

open Finset Filter Topology
open scoped Classical ComplexOrder

open Free Program RankRing
variable {R I J V : Type} [Ring R] [StarRing R] (D : Scale R)

def coupled (l r : J → I) (M : J → Expr V) : I ⊕ J → Expr (I ⊕ V)
  | .inl i => difference (.const 1) (.var (.inl i))
  | .inr j => .mul (.mul (.add (.const 1) (.var (.inl (l j)))) (rename Sum.inr (M j)))
      (.add (.const 1) (.var (.inl (r j))))

def rewards [Algebra ℂ R] [Fintype I] (τ : R → ℝ) (l r : J → I) (M : J → Expr V) : Set ℝ :=
  {s | ∃ (X : V → R) (P : I → R), (∀ v, X v ∈ unitary R) ∧
    (∀ i, IsStarProjection (P i)) ∧
    (∀ j, P (l j)*ringValue (algebraMap ℂ R) X (M j)*P (r j) = 0) ∧
    ∑ i, τ (P i) = s}

def chargesAt [Algebra ℂ R] [Fintype J] (L : J → Expr V) : Set ℝ :=
  {s | ∃ X : V → R, (∀ v, X v ∈ unitary R) ∧
    ∑ j, D.rk (ringValue (algebraMap ℂ R) X (L j)) = s}

end BoundaryDomains.Simultaneous
