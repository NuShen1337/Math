import Statement.Inverse.Dimension.RankData

/-! # Elementary identities for corners -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}

theorem sq (hp : IsStarProjection P) : P*P=P :=
  hp.isIdempotentElem

theorem sa (hp : IsStarProjection P) : star P=P :=
  hp.isSelfAdjoint

theorem flip (hp : IsStarProjection P) (hq : IsStarProjection Q) (h : P*Q=Q) :
    Q*P=Q := by
  simpa only [star_mul,sa hp,sa hq] using congrArg star h

theorem rev (hp : IsStarProjection P) (hq : IsStarProjection Q) (h : P*Q=0) :
    Q*P=0 := by
  simpa only [star_mul,sa hp,sa hq,star_zero] using congrArg star h

omit [StarRing R] in
theorem nest (h : P*Q=Q) (g : Q*A=A) : P*A=A := by
  rw [← g,← mul_assoc,h]

omit [StarRing R] in
theorem cut_eq (h : A*B=0) : A*(1-B)=A := by
  rw [mul_sub,mul_one,h,sub_zero]

omit [StarRing R] in
theorem cut_zero (h : A*B=A) : A*(1-B)=0 := by
  rw [mul_sub,mul_one,h,sub_self]

theorem Between.symm (h : Between P Q U) : Between Q P (star U) := by
  have hp : star P=P := by rw [← h.left,star_mul,star_star]
  have hq : star Q=Q := by rw [← h.right,star_mul,star_star]
  exact ⟨by rw [star_star,h.right],by rw [star_star,h.left],
    by simpa only [star_mul,hq] using congrArg star h.tgt,
    by simpa only [star_mul,hp] using congrArg star h.src⟩

theorem Between.trans (h : Between P Q U) (g : Between Q A T) :
    Between P A (T*U) := by
  refine ⟨?_,?_,by rw [mul_assoc,h.src],by rw [← mul_assoc,g.tgt]⟩
  · rw [star_mul,mul_assoc,← mul_assoc (star T),g.left,h.tgt,h.left]
  · rw [star_mul,← mul_assoc,mul_assoc T,h.right,g.src,g.right]

theorem between_self (hp : IsStarProjection P) : Between P P P := by
  exact ⟨by rw [sa hp,sq hp],by rw [sa hp,sq hp],sq hp,sq hp⟩

end BoundaryDomains.Free
