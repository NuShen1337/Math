import Statement.Inverse.Dimension.DimensionData

/-! # Rank error, partial isometries and orthogonal decompositions -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}

def Scale.Close (D : Scale R) (b : ℝ) (X Y : R) : Prop := D.rk (X-Y) ≤ b

structure Between (P Q U : R) : Prop where
  left : star U * U = P
  right : U * star U = Q
  src : U * P = U
  tgt : Q * U = U

structure Family (F : I → R) : Prop where
  proj : ∀ i, IsStarProjection (F i)
  disj : ∀ i j, i ≠ j → F i * F j = 0

end BoundaryDomains.Free
