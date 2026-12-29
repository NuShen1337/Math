import Theoretical.Inverse.Payment.GamePrice
import Theoretical.Inverse.Payment.ShiftCap

/-! # All terms other than the translate charge are nonnegative -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset
open scoped Classical

variable {R I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B P Q X Y Z U H : R}
  {D : Scale R} {L : Subring R} {F : Coeff}

theorem shifts_nonneg (D : Scale R) (P Z : R) (n : ℕ) : 0 ≤ shifts D P Z n :=
  sum_nonneg fun _ _ => D.rank_nonneg _

theorem clashes_nonneg (D : Scale R) (f : I → R) (e : Finset (I × I)) :
    0 ≤ clashes D f e :=
  sum_nonneg fun _ _ => D.rank_nonneg _

theorem Game.local_nonneg (G : Game n q) (D : Scale R) (P : R) (f : Fin n → R) :
    0 ≤ G.localCost D P f :=
  add_nonneg (add_nonneg (sum_nonneg fun _ _ => D.rank_nonneg _)
    (sum_nonneg fun _ _ => D.rank_nonneg _)) (clashes_nonneg _ _ _)

theorem probe_cells (hp : IsStarProjection P) (Z : R) (hw : star X=X) (n : ℕ) :
    Cells P (fun i : Fin n => probe P Z X i.val) := by
  constructor
  · intro i
    unfold probe
    rw [← mul_assoc,← mul_assoc,sq hp]
  · intro i
    unfold probe
    simp only [star_mul,star_star,sa hp,hw,mul_assoc]

end BoundaryDomains.Payment
