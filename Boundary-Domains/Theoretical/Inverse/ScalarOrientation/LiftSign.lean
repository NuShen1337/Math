import Theoretical.Inverse.RankIdeal.RankStar
import Theoretical.Foundations.Corners.CornerLift

/-! # Rank-quotient projections lift to exact range projections -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {d m : ℕ} {D : Tower} {A B X Y : D.Space} {c e : ℂ →+* D.Space}
variable {x y : ℝ} {z : ℂ}

theorem reduce_eventual {U V : D.Rows} (h : ∀ᶠ i in (D.ω : Filter D.index), U i = V i) :
    D.reduce U = D.reduce V := by
  rw [reduce_eq,Tower.null]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h] with i hi
  simp [hi]

theorem projection_rows (hx : star X = X) (he : X*X = X) :
    ∃ P : D.Rows, D.reduce P = X ∧ ∀ i, IsProjection (P i) := by
  obtain ⟨A,rfl⟩ := reduce_onto D X
  choose P hp hr using fun i => projection_onto (A i).mulVecLin.range
  choose B hB using fun i => range_factor (hr i).le
  have ha : (P : D.Rows) * A = A :=
    funext fun i => (hp i).mul_eq_of_range (hr i).ge
  have hP : A * (B : D.Rows) = P := funext hB
  have hs : star (D.reduce P) = D.reduce P := by
    rw [reduce_star]
    exact congrArg D.reduce (funext fun i => (hp i).hermitian)
  have h₁ : D.reduce P * D.reduce A = D.reduce A := by rw [← map_mul,ha]
  have h₂ : D.reduce A * D.reduce P = D.reduce P := by
    rw [← hP,map_mul,← mul_assoc,he]
  have hm := congrArg star h₁
  rw [star_mul,hx,hs,h₂] at hm
  exact ⟨P,hm,hp⟩

end BoundaryDomains.RankRing
