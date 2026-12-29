import Theoretical.Inverse.Dimension.RankCalculus

/-! # Intersecting a projection with the kernel of a map -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}

variable (D : Scale R)

theorem Scale.cut (hp : IsStarProjection P) (A : R) :
    ∃ Q, IsStarProjection Q ∧ P*Q=Q ∧ A*Q=0 ∧ D.tr Q = D.tr P - D.rk (A*P) := by
  let T := D.rs (A*P)
  have ht : IsStarProjection T := D.proj _
  have he : T*P=T := D.rs_le (by rw [mul_assoc,sq hp])
  have hg : P*T=T := by simpa only [star_mul,sa hp,sa ht] using congrArg star he
  have hf : A*T=A*P := by
    have hu : A*P*T=A*P := D.fixed _
    rwa [mul_assoc,hg] at hu
  exact ⟨P-T,ht.sub_of_mul_eq_right hp hg,by rw [mul_sub,sq hp,hg],
    by rw [mul_sub,hf,sub_self],map_sub _ _ _⟩

theorem Scale.constrain (hp : IsStarProjection P) (hr : D.rk (A*P) ≤ x) :
    ∃ Q, IsStarProjection Q ∧ P*Q=Q ∧ A*Q=0 ∧ D.tr P ≤ D.tr Q+x := by
  obtain ⟨Q,hq,he,hf,ht⟩ := D.cut hp A
  exact ⟨Q,hq,he,hf,by linarith⟩

end BoundaryDomains.Free
