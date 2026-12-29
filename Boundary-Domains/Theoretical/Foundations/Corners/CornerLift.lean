import Theoretical.Foundations.Coefficients.FieldSupport
import Theoretical.Foundations.Costs.RankComparison
import Theoretical.Foundations.Corners.ResidualVertex

/-! # Projection to a prescribed corner at fixed rank -/

noncomputable section
namespace BoundaryDomains

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {d : ℕ} {E D P Q X A : Square d} {r : ℝ}

theorem range_factor (h : Q.mulVecLin.range ≤ A.mulVecLin.range) :
    ∃ B : Square d, A*B = Q := by
  have hc (i : Fin d) : Q *ᵥ Pi.single i 1 ∈ A.mulVecLin.range :=
    h (show Q *ᵥ Pi.single i 1 ∈ Q.mulVecLin.range from ⟨_,rfl⟩)
  choose c he using hc
  refine ⟨Matrix.of (fun i j => c j i),Matrix.ext_of_mulVec_single fun i => ?_⟩
  rw [← mulVec_mulVec,mulVec_single_one]
  exact he i

theorem corner_lift_norm (he : IsProjection E)
    (hs : P * X = X) (hq : IsProjection (E * X)) (hr : ‖(1-E)*P‖ ≤ r) :
    (1-r^2) * ‖X‖^2 ≤ 1 := by
  have hd := Residual.complement he
  have eq (F : Square d) (hf : IsProjection F) :
      (F*X)ᴴ * (F*X) = Xᴴ * (F * X) := by
    rw [conjTranspose_mul,hf.hermitian,Matrix.mul_assoc,← Matrix.mul_assoc F,hf.idem]
  have hdecomp : (E*X)ᴴ*(E*X) + ((1-E)*X)ᴴ*((1-E)*X) = Xᴴ*X := by
    rw [eq E he,eq _ hd,← Matrix.mul_add,← Matrix.add_mul,add_sub_cancel,Matrix.one_mul]
  have h₁ : ‖(1-E)*X‖ ≤ r*‖X‖ := by
    calc
      _ = ‖((1-E)*P)*X‖ := by rw [Matrix.mul_assoc,hs]
      _ ≤ _ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg X))
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
  have h₃ := norm_add_le ((E*X)ᴴ*(E*X)) (((1-E)*X)ᴴ*((1-E)*X))
  rw [hdecomp,l2_opNorm_conjTranspose_mul_self,hq.hermitian,hq.idem,
    l2_opNorm_conjTranspose_mul_self] at h₃
  rw [mul_pow] at h₂
  nlinarith [hq.norm_le_one]

/-- The image of E on the range of P has full rank. The witness X
lifts its orthogonal projection back into the range of P. -/
theorem project_to_corner (he : IsProjection E) (hp : IsProjection P)
    (hr : ‖(1-E)*P‖ ≤ r) (hu : r < 1) :
    ∃ Q X : Square d, IsProjection Q ∧ Q.rank = P.rank ∧ E*Q = Q ∧
      P*X = X ∧ E*X = Q ∧ (1-r^2)*‖X‖^2 ≤ 1 := by
  obtain ⟨Q,hq,hQ⟩ := projection_onto (E*P).mulVecLin.range
  have hi : Q.rank = (E*P).rank := by rw [rank,hQ]; rfl
  have hle : ‖P-E*P‖ < 1 := by simpa [Matrix.sub_mul] using hr.trans_lt hu
  have hrank := (hp.rank_of_close hle).antisymm (rank_mul_le_right _ _)
  obtain ⟨B,hb⟩ := range_factor hQ.le
  have hs : P * (P*B) = P*B := by rw [← Matrix.mul_assoc,hp.idem]
  have hx : E * (P*B) = Q := by rw [← Matrix.mul_assoc,hb]
  have hs' : E * Q = Q := by rw [← hx,← Matrix.mul_assoc,he.idem]
  refine ⟨Q,P*B,hq,hi.trans hrank.symm,hs',hs,hx,?_⟩
  exact corner_lift_norm he hs (hx.symm ▸ hq) hr

theorem corner_middle (he : IsProjection E) (hp : IsProjection P)
    (hu : ‖(1-E)*P‖ ≤ r) (hv : ‖(1-E)*Q‖ ≤ r) :
    ‖P*E*Q‖ ≤ ‖P*Q‖ + r^2 := by
  have hd := Residual.complement he
  have eq : P*E*Q = P*Q - ((1-E)*P)ᴴ*((1-E)*Q) := by
    rw [conjTranspose_mul,hd.hermitian,hp.hermitian,
      Matrix.mul_assoc P (1-E),← Matrix.mul_assoc (1-E),hd.idem,
      Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,sub_sub_cancel,Matrix.mul_assoc]
  rw [eq]
  apply (norm_sub_le _ _).trans
  apply add_le_add_right
  apply (norm_mul_le _ _).trans
  rw [l2_opNorm_conjTranspose,sq]
  exact mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu)

theorem corner_cross {Y B : Square d} {z : ℝ} (he : IsProjection E) (hp : IsProjection P)
    (hu : ‖(1-E)*P‖ ≤ r) (hv : ‖(1-E)*Q‖ ≤ r) (hr : r < 1)
    (hz : ‖P*Q‖ ≤ z) (hs : P*X = X) (ht : Q*Y = Y)
    (ha : E*X = A) (hb : E*Y = B) (hA : IsProjection A)
    (hx : (1-r^2)*‖X‖^2 ≤ 1) (hy : (1-r^2)*‖Y‖^2 ≤ 1) :
    ‖A*B‖ ≤ (z+r^2)/(1-r^2) := by
  have hn := (norm_nonneg _).trans hu
  have hpos : 0 < 1-r^2 := by nlinarith
  have hx' : Xᴴ * P = Xᴴ := by
    have e := congrArg Matrix.conjTranspose hs
    rwa [conjTranspose_mul,hp.hermitian] at e
  have hx'' : Xᴴ * E = A := by
    have e := congrArg Matrix.conjTranspose ha
    rwa [conjTranspose_mul,he.hermitian,hA.hermitian] at e
  have hrep : Xᴴ * (P*E*Q) * Y = A*B := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hx',Matrix.mul_assoc,ht,
      Matrix.mul_assoc,hb]
    rw [← hx'',← hb,Matrix.mul_assoc Xᴴ E,← Matrix.mul_assoc E,he.idem]
  have hxy : (1-r^2) * (‖X‖ * ‖Y‖) ≤ 1 := by
    nlinarith [mul_nonneg hpos.le (sq_nonneg (‖X‖-‖Y‖))]
  have hmid := (corner_middle he hp hu hv).trans (add_le_add_left hz _)
  rw [← hrep]
  calc
    _ ≤ ‖Xᴴ * (P * E * Q)‖ * ‖Y‖ := norm_mul_le _ _
    _ ≤ ‖Xᴴ‖ * (z+r^2) * ‖Y‖ := by
      exact mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left hmid (norm_nonneg _))) (norm_nonneg _)
    _ = (z+r^2) * (‖X‖ * ‖Y‖) := by rw [l2_opNorm_conjTranspose]; ring
    _ ≤ _ := by
      rw [le_div_iff₀ hpos,mul_comm _ (1-r^2),← mul_assoc,mul_comm (1-r^2),mul_assoc]
      exact mul_le_of_le_one_right ((norm_nonneg _).trans hmid) hxy

end BoundaryDomains
