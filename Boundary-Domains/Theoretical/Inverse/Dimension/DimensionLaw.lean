import Theoretical.Inverse.Dimension.CornerRules

/-! # Support monotonicity and rank of products -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}

variable (D : Scale R)

theorem Scale.le (hp : IsStarProjection P) (hq : IsStarProjection Q) (h : P*Q=Q) :
    D.tr Q ≤ D.tr P := by
  simpa only [map_sub,sub_nonneg] using D.pos _ (hq.sub_of_mul_eq_right hp h)

theorem Scale.rs_le (h : X*P=X) : D.rs X * P = D.rs X := by
  have e := D.kills X (1-P) (cut_zero h)
  rwa [mul_sub,mul_one,sub_eq_zero,eq_comm] at e

theorem Scale.rank_proj (hp : IsStarProjection P) : D.rk P = D.tr P := by
  have e := D.rs_le (sq hp)
  have h := D.fixed P
  exact congrArg D.tr (e.symm.trans (by simpa only [star_mul,sa hp,sa (D.proj _)] using congrArg star h))

theorem Scale.rank_zero : D.rk 0 = 0 := by
  rw [D.rank_proj (.zero R),map_zero]

theorem Scale.rank_one : D.rk 1 = 1 := by
  rw [D.rank_proj (.one R),D.unit]

theorem Scale.rank_star (A : R) : D.rk (star A) = D.rk A :=
  D.balance _

theorem Scale.rank_nonneg (A : R) : 0 ≤ D.rk A :=
  D.pos _ (D.proj _)

theorem Scale.rank_le (hp : IsStarProjection P) (h : X*P=X) : D.rk X ≤ D.tr P :=
  D.le hp (D.proj _) (by simpa only [star_mul,sa hp,sa (D.proj _)] using congrArg star (D.rs_le h))

theorem Scale.rank_mul (A B : R) : D.rk (A*B) ≤ D.rk B :=
  D.rank_le (D.proj _) (by rw [mul_assoc,D.fixed])

theorem Scale.rank_right (A B : R) : D.rk (A*B) ≤ D.rk A := by
  rw [← D.rank_star (A*B),star_mul]
  exact (D.rank_mul _ _).trans_eq (D.rank_star _)

theorem Scale.rank_neg (A : R) : D.rk (-A) = D.rk A := by
  have h : ∀ B, D.rk (-B) ≤ D.rk B := fun B => by
    simpa only [neg_one_mul] using D.rank_mul (-1) B
  exact (h A).antisymm (by simpa only [neg_neg] using h (-A))

end BoundaryDomains.Free
