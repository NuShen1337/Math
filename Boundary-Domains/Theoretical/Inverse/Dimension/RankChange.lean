import Theoretical.Inverse.Dimension.DimensionSum

/-! # Changing one factor at a time in the rank metric -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}

variable {D : Scale R}

theorem Scale.near (D : Scale R) (X : R) (hx : 0 ≤ x) : D.Close x X X := by
  simpa only [Close,sub_self,D.rank_zero] using hx

theorem Scale.Close.weak (h : D.Close x A B) (he : x ≤ y) : D.Close y A B :=
  le_trans h he

theorem Scale.Close.symm (h : D.Close x A B) : D.Close x B A := by
  unfold Close
  rwa [D.rank_symm]

theorem Scale.Close.trans (h : D.Close x A B) (g : D.Close y B C) : D.Close (x+y) A C := by
  unfold Close
  rw [← sub_add_sub_cancel A B C]
  exact (D.rank_add _ _).trans (add_le_add h g)

theorem Scale.Close.adj (h : D.Close x A B) : D.Close x (star A) (star B) := by
  unfold Close
  rwa [← star_sub,D.rank_star]

theorem Scale.Close.neg (h : D.Close x A B) : D.Close x (-A) (-B) := by
  unfold Close
  rwa [neg_sub_neg,D.rank_symm]

theorem Scale.Close.left (h : D.Close x A B) (C : R) : D.Close x (C*A) (C*B) := by
  unfold Close
  rw [← mul_sub]
  exact (D.rank_mul _ _).trans h

theorem Scale.Close.right (h : D.Close x A B) (C : R) : D.Close x (A*C) (B*C) := by
  unfold Close
  rw [← sub_mul]
  exact (D.rank_right _ _).trans h

theorem Scale.Close.mul (h : D.Close x A B) (g : D.Close y X Y) :
    D.Close (x+y) (A*X) (B*Y) :=
  (h.right X).trans (g.left B)

theorem Scale.Close.add (h : D.Close x A B) (g : D.Close y X Y) :
    D.Close (x+y) (A+X) (B+Y) := by
  unfold Close
  rw [add_sub_add_comm]
  exact (D.rank_add _ _).trans (add_le_add h g)

theorem Scale.Close.sub (h : D.Close x A B) (g : D.Close y X Y) :
    D.Close (x+y) (A-X) (B-Y) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem Scale.Close.trace (h : D.Close x A B) (ha : IsStarProjection A)
    (hb : IsStarProjection B) : D.tr A ≤ D.tr B + x := by
  rw [← D.rank_proj ha,← D.rank_proj hb]
  exact (D.rank_diff _ _).trans (add_le_add le_rfl h)

end BoundaryDomains.Free
