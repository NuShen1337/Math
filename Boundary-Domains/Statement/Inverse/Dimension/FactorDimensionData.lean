import Statement.Inverse.Dimension.RankData

/-! # One by one matrices and scalar supports -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}

def singleBlock (X : R) : Matrix Unit Unit R := Matrix.of fun _ _ => X

structure CutAt (τ : R → ℂ) (X P : R) : Prop where
  proj : IsStarProjection P
  fixed : X*P=X
  kills : ∀ Y, X*Y=0 → P*Y=0
  approx : ∀ ε : ℝ, 0 < ε →
    ∃ Y, IsStarProjection (Y*X) ∧ (τ P).re < (τ (Y*X)).re + ε

end BoundaryDomains.Free
