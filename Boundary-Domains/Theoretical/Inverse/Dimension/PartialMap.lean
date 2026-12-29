import Theoretical.Inverse.Dimension.DimensionSum

/-! # Extending a subprojection by comparison -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}

variable (D : Scale R)

include D in
theorem Scale.source (hp : IsStarProjection P) (h : star U * U = P) : U*P=U := by
  apply sub_eq_zero.mp
  apply D.proper
  have he : star U * (U*P-U) = 0 := by rw [mul_sub,← mul_assoc,h,sq hp,sub_self]
  rw [star_sub,star_mul,sub_mul,mul_assoc,he,mul_zero,sub_zero]

theorem Scale.image (hp : IsStarProjection P) (h : star U * U = P) :
    IsStarProjection (U*star U) ∧ Between P (U*star U) U ∧ D.tr (U*star U)=D.tr P := by
  have hs := D.source hp h
  have ht : U*star U*U=U := by rw [mul_assoc,h,hs]
  exact ⟨⟨show U*star U*(U*star U)=_ by rw [← mul_assoc,ht],
    show star (U*star U)=_ by rw [star_mul,star_star]⟩,⟨h,rfl,hs,ht⟩,by rw [D.cyclic,h]⟩

theorem Scale.take (hp : IsStarProjection P) (hq : IsStarProjection Q) (h : D.tr P ≤ D.tr Q) :
    ∃ A, IsStarProjection A ∧ Q*A=A ∧ D.tr A=D.tr P ∧ ∃ U, Between P A U := by
  obtain ⟨U,hu,hv⟩ := D.compare P Q hp hq h
  obtain ⟨ha,he,ht⟩ := D.image hp hu
  exact ⟨_,ha,by rw [← mul_assoc,hv],ht,U,he⟩

theorem Scale.transport (hp : IsStarProjection P) (hq : IsStarProjection Q)
    (h : D.tr P = D.tr Q) : ∃ U, Between P Q U := by
  obtain ⟨A,ha,he,ht,hv⟩ := D.take hp hq h.le
  rwa [D.tr_eq hq ha he (h.symm.trans ht.symm)]

end BoundaryDomains.Free
