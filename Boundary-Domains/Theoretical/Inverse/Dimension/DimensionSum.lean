import Theoretical.Inverse.Dimension.DimensionLaw

/-! # The support of a sum loses at most the sum of the two ranks -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}

variable (D : Scale R)

theorem Scale.rank_add (A B : R) : D.rk (A+B) ≤ D.rk A + D.rk B := by
  let P := D.rs A
  let Q := D.rs (B*(1-P))
  have hp : IsStarProjection P := D.proj _
  have hq : IsStarProjection Q := D.proj _
  have he : Q*P = 0 := D.kills _ _ (by rw [mul_assoc,hp.one_sub_mul_self,mul_zero])
  have hf := rev hq hp he
  have ha : A*P=A := D.fixed _
  have hb : B*(1-P)*Q = B*(1-P) := D.fixed _
  rw [mul_assoc,sub_mul,one_mul,hf,sub_zero,mul_sub,mul_one] at hb
  have hac : A*Q = 0 := by rw [← ha,mul_assoc,hf,mul_zero]
  have h : (A+B)*(P+Q) = A+B := by
    rw [add_mul,mul_add,mul_add,ha,hac,hb]
    abel
  refine (D.rank_le (hp.add hq hf) h).trans ?_
  rw [map_add]
  exact add_le_add le_rfl (D.rank_right _ _)

theorem Scale.rank_sub (A B : R) : D.rk (A-B) ≤ D.rk A + D.rk B := by
  rw [sub_eq_add_neg]
  exact (D.rank_add _ _).trans_eq (by rw [D.rank_neg])

theorem Scale.rank_symm (A B : R) : D.rk (A-B) = D.rk (B-A) := by
  rw [← neg_sub B A,D.rank_neg]

theorem Scale.rank_diff (A B : R) : D.rk A ≤ D.rk B + D.rk (A-B) :=
  calc
    _ = D.rk (B+(A-B)) := by rw [add_comm B,sub_add_cancel]
    _ ≤ _ := D.rank_add _ _

theorem Scale.rank_sum (s : Finset I) (f : I → R) :
    D.rk (∑ i ∈ s, f i) ≤ ∑ i ∈ s, D.rk (f i) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty,D.rank_zero,le_refl]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (D.rank_add _ _).trans (add_le_add le_rfl ih)

theorem Scale.tr_zero (hp : IsStarProjection P) (h : D.tr P = 0) : P=0 :=
  D.faithful _ (by rw [sa hp,sq hp,h])

include D in
theorem Scale.proper (h : star X * X = 0) : X=0 :=
  D.faithful _ (by rw [h,map_zero])

theorem Scale.tr_eq (hp : IsStarProjection P) (hq : IsStarProjection Q)
    (h : P*Q=Q) (e : D.tr P = D.tr Q) : P=Q :=
  sub_eq_zero.mp (D.tr_zero (hq.sub_of_mul_eq_right hp h) (by rw [map_sub,e,sub_self]))

end BoundaryDomains.Free
