import Theoretical.Inverse.Dimension.RankChange

/-! # From agreement on a subprojection to rank distance -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}

variable {D : Scale R}

theorem Scale.Close.sum {f g : I → R} (s : Finset I)
    (h : ∀ i ∈ s, D.Close x (f i) (g i)) :
    D.Close (s.card*x) (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  unfold Close
  rw [← sum_sub_distrib]
  refine (D.rank_sum _ _).trans ?_
  simpa only [sum_const,nsmul_eq_mul] using
    sum_le_sum (s:=s) (f:=fun i => D.rk (f i - g i)) (g:=fun _ => x) h

theorem Scale.Close.scale [Algebra ℂ R] (h : D.Close x A B) (c : ℂ) :
    D.Close x (c • A) (c • B) := by
  simpa only [Algebra.smul_def] using h.left (algebraMap ℂ R c)

theorem Scale.Close.equal (h : D.Close 0 A B) : A = B := by
  have he := D.tr_zero (D.proj (A-B)) (le_antisymm h (D.rank_nonneg _))
  have ht := D.fixed (A-B)
  rw [he,mul_zero] at ht
  exact sub_eq_zero.mp ht.symm

theorem Scale.Close.zero (h : D.Close x A 0) : D.rk A ≤ x := by
  simpa only [Close,sub_zero] using h

theorem Scale.of_zero (h : D.rk A ≤ x) : D.Close x A 0 := by
  simpa only [Close,sub_zero] using h

theorem Scale.agree (D : Scale R) (hp : IsStarProjection P) (hq : IsStarProjection Q)
    (he : P*Q=Q) (ha : A*P=A) (hb : B*P=B) (h : A*Q=B*Q) :
    D.Close (D.tr P - D.tr Q) A B := by
  rw [← map_sub]
  exact D.rank_le (hq.sub_of_mul_eq_right hp he) (by
    rw [mul_sub,sub_mul,sub_mul,ha,hb,h,sub_self,sub_zero])

theorem Scale.overlap (D : Scale R) (ha : IsStarProjection A) (hb : IsStarProjection B)
    (hq : IsStarProjection Q) (h : A*Q=Q) (g : B*Q=Q) :
    D.Close (D.tr A + D.tr B - 2*D.tr Q) A B := by
  have hx : D.Close (D.tr A-D.tr Q) A Q := by
    unfold Close
    rw [D.rank_proj (hq.sub_of_mul_eq_right ha h),map_sub]
  have hy : D.Close (D.tr B-D.tr Q) B Q := by
    unfold Close
    rw [D.rank_proj (hq.sub_of_mul_eq_right hb g),map_sub]
  exact (hx.trans hy.symm).weak (by linarith)

end BoundaryDomains.Free
