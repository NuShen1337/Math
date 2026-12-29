import Theoretical.Inverse.Dimension.DimensionSum
import Statement.Inverse.Payment.PayData

/-! # A support projection preserves the kernel of every right multiple -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset
open scoped Classical

variable {R I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B P Q X Y Z U H : R}
  {D : Scale R} {L : Subring R} {F : Coeff}

theorem support_product (D : Scale R) (A B : R) :
    D.rk (D.rs A * B) = D.rk (A*B) := by
  have h₁ : A * (B * (1-D.rs (A*B))) = 0 := by
    rw [← mul_assoc]
    exact cut_zero (D.fixed _)
  have h₂ := D.kills _ _ h₁
  rw [← mul_assoc,mul_sub,mul_one,sub_eq_zero,eq_comm] at h₂
  refine le_antisymm (D.rank_le (D.proj _) h₂) ?_
  exact (D.rank_mul A (D.rs A * B)).trans' (by rw [← mul_assoc,D.fixed])

theorem Closed.cut (hc : Closed D L) (hp : IsStarProjection P)
    (hP : P ∈ L) (hA : A ∈ L) :
    ∃ Q ∈ L, IsStarProjection Q ∧ P*Q=Q ∧ A*Q=0 ∧ D.tr Q = D.tr P - D.rk (A*P) := by
  let T := D.rs (A*P)
  have ht : IsStarProjection T := D.proj _
  have he : T*P=T := D.rs_le (by rw [mul_assoc,sq hp])
  have hg : P*T=T := by simpa only [star_mul,sa hp,sa ht] using congrArg star he
  have hf : A*T=A*P := by
    have hu : A*P*T=A*P := D.fixed _
    rwa [mul_assoc,hg] at hu
  exact ⟨P-T,L.sub_mem hP (hc.supports _ (L.mul_mem hA hP)),ht.sub_of_mul_eq_right hp hg,
    by rw [mul_sub,sq hp,hg],by rw [mul_sub,hf,sub_self],map_sub _ _ _⟩

end BoundaryDomains.Payment
