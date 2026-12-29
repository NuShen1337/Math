import Theoretical.Inverse.Payment.RightProduct

/-! # Keeping the eigenspace at one pays only the idempotence defect -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset
open scoped Classical

variable {R I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B P Q X Y Z U H : R}
  {D : Scale R} {L : Subring R} {F : Coeff}

theorem Closed.at_one (hc : Closed D L) (hA : A ∈ L) (ha : P*A=A) :
    ∃ Q ∈ L, IsStarProjection Q ∧ P*Q=Q ∧ A*Q=Q ∧
      D.rk A ≤ D.tr Q + D.rk (A-A*A) := by
  let Q := 1-D.rs (1-A)
  have he : A*Q=Q := by
    have h₀ := cut_zero (D.fixed (1-A))
    rw [sub_mul,one_mul,sub_eq_zero,eq_comm] at h₀
    exact h₀
  have hp : IsStarProjection Q := (D.proj _).one_sub
  refine ⟨Q,L.sub_mem L.one_mem (hc.supports _ (L.sub_mem L.one_mem hA)),hp,
    nest ha he,he,?_⟩
  have h₁ : A = Q*A + D.rs (1-A)*A := by unfold Q; rw [sub_mul,one_mul,sub_add_cancel]
  calc
    _ ≤ D.rk (Q*A) + D.rk (D.rs (1-A)*A) := by
      exact (congrArg D.rk h₁).le.trans (D.rank_add _ _)
    _ ≤ D.tr Q + D.rk (A-A*A) := by
      refine add_le_add ((D.rank_right _ _).trans_eq (D.rank_proj hp)) ?_
      rw [support_product,sub_mul,one_mul]

end BoundaryDomains.Payment
