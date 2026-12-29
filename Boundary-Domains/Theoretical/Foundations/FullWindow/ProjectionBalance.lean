import Theoretical.Foundations.FullWindow.IntertwiningNorm
import Theoretical.Foundations.GameRepair.OrthogonalCost

/-! # The two one-sided distances between equal-rank subspaces agree -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I : Type} {d m n b : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D P Q : Square d}

theorem complement_product (hp : IsProjection P) (hq : IsProjection Q) :
    ((1-P)*Q)ᴴ*((1-P)*Q) = Q-Q*P*Q := by
  have he := Residual.complement hp
  rw [conjTranspose_mul,hq.hermitian,he.hermitian,Matrix.mul_assoc,
    ← Matrix.mul_assoc (1-P),he.idem,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,
    hq.idem,Matrix.mul_assoc]

theorem equal_rank_lift (hp : IsProjection P)
    (hr : Q.rank = P.rank) (he : ‖(1-Q)*P‖ < 1) :
    ∃ D : Square d, Q*P*D = Q := by
  have hl : ‖P-Q*P‖ < 1 := by simpa [Matrix.sub_mul] using he
  have hi : (Q*P).mulVecLin.range ≤ Q.mulVecLin.range := by
    rw [mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  have hc : Q.rank ≤ (Q*P).rank := hr.le.trans (hp.rank_of_close hl)
  exact range_factor (Submodule.eq_of_le_of_finrank_le hi hc).ge

theorem turned_distance (hp : IsProjection P) (hq : IsProjection Q)
    (hr : Q.rank = P.rank) : ‖(1-P)*Q‖ ≤ ‖(1-Q)*P‖ := by
  by_cases he : ‖(1-Q)*P‖ < 1
  · obtain ⟨D,hd⟩ := equal_rank_lift hp hr he
    have ha : IsSelfAdjoint (Q-Q*P*Q) := by
      change (Q-Q*P*Q)ᴴ = Q-Q*P*Q
      rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,hq.hermitian,hp.hermitian,
        Matrix.mul_assoc]
    have h : (Q-Q*P*Q)*(Q*P) = (Q*P)*(P-P*Q*P) := by
      rw [Matrix.sub_mul,Matrix.mul_sub,← Matrix.mul_assoc,hq.idem,Matrix.mul_assoc Q P P,
        hp.idem,← Matrix.mul_assoc _ Q P,Matrix.mul_assoc (Q*P) Q Q,hq.idem,
        Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc,
        ← Matrix.mul_assoc P (P*Q) P,← Matrix.mul_assoc P P Q,hp.idem,Matrix.mul_assoc P Q P]
    have hs : (Q-Q*P*Q)*(Q*P*D) = Q-Q*P*Q := by
      rw [hd,Matrix.sub_mul,hq.idem,Matrix.mul_assoc _ Q Q,hq.idem]
    have hn := lift_norm ha h hs
    rw [← complement_product hp hq,← complement_product hq hp,
      l2_opNorm_conjTranspose_mul_self,l2_opNorm_conjTranspose_mul_self] at hn
    nlinarith [norm_nonneg ((1-Q)*P)]
  · refine (norm_mul_le _ _).trans ?_
    exact (mul_le_of_le_one_right (norm_nonneg _) hq.norm_le_one).trans
      ((Residual.complement hp).norm_le_one.trans (le_of_not_gt he))

theorem two_sided_distance (hp : IsProjection P) (hq : IsProjection Q)
    (hr : Q.rank = P.rank) : ‖Q-P‖^2 ≤ 2*‖(1-Q)*P‖^2 := by
  have ho : ((1-Q)*P)ᴴ*(-(Q*(1-P))) = 0 := by
    rw [conjTranspose_mul,(Residual.complement hq).hermitian,Matrix.mul_neg,
      Matrix.mul_assoc,← Matrix.mul_assoc (1-Q),Matrix.sub_mul,Matrix.one_mul,hq.idem,
      sub_self,Matrix.zero_mul,Matrix.mul_zero,neg_zero]
  have he : (1-Q)*P + -(Q*(1-P)) = P-Q := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one]
    abel
  have hi := orthogonal_cost ho
  rw [he,norm_sub_rev,norm_neg,← l2_opNorm_conjTranspose (Q*(1-P)),conjTranspose_mul,
    hq.hermitian,(Residual.complement hp).hermitian] at hi
  have hm := pow_le_pow_left₀ (norm_nonneg _) (turned_distance hp hq hr) 2
  linarith

end BoundaryDomains.Saturation
