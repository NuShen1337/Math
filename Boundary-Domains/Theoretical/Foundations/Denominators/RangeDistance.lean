import Theoretical.Foundations.Denominators.PlaneDifference

/-! # The rounded projection moves by at most twice the mesh error -/

noncomputable section
namespace BoundaryDomains.GridCost

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d r m n b N : ℕ} {A B : Block ℂ d r} {P Q : Square d}
variable {V : Type*} {E : V → V → Prop} {η z τ : ℝ}

theorem stable_left (ha : Aᴴ*A=1) (he : ‖A-B‖ ≤ 1/4)
    {R : Block ℂ r d} (hq : IsProjection Q) (hr : B*R=Q) : ‖R‖ ≤ 4/3 := by
  have h : ‖Aᴴ‖ ≤ 1 := by rw [l2_opNorm_conjTranspose]; exact Bounds.ortho_norm ha
  have ht := (l2_opNorm_mul Aᴴ (A*R)).trans (mul_le_of_le_one_left (norm_nonneg _) h)
  rw [← Matrix.mul_assoc,ha,Matrix.one_mul] at ht
  have hu : ‖(A-B)*R‖ ≤ (1/4:ℝ)*‖R‖ :=
    (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))
  have hv := norm_add_le ((A-B)*R) (B*R)
  rw [Matrix.sub_mul,sub_add_cancel,hr] at hv
  rw [Matrix.sub_mul,hr] at hu
  linarith [hq.norm_le_one]

theorem orthogonal_part {R : Block ℂ r d} (hp : IsProjection P)
    (ha : P*A=A) (hr : B*R=Q) : ‖(1-P)*Q‖ ≤ ‖B-A‖*‖R‖ := by
  have he : (1-P)*(B-A)*R = (1-P)*Q := by
    rw [Matrix.mul_sub,Matrix.sub_mul (1:Square d) P A,Matrix.one_mul,ha,sub_self,
      sub_zero,Matrix.mul_assoc,hr]
  rw [← he]
  refine (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (l2_opNorm_mul _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (Bounds.complement hp).norm_le_one)

theorem range_distance (ha : Aᴴ*A=1) (hp : A*Aᴴ=P) (hp' : IsProjection P)
    (hq : IsProjection Q) (hb : Q*B=B) {R : Block ℂ r d} (hr : B*R=Q)
    (he : ‖A-B‖ ≤ η) (ht : η ≤ 1/4) : ‖P-Q‖ ≤ 2*η := by
  have hn := (norm_nonneg _).trans he
  apply plane_close hp' hq hn
  · have hc : ‖Aᴴ‖ ≤ 1 := by rw [l2_opNorm_conjTranspose];exact Bounds.ortho_norm ha
    exact (orthogonal_part hq hb hp).trans ((mul_le_of_le_one_right (norm_nonneg _) hc).trans he)
  · have h : P*A=A := by rw [← hp,Matrix.mul_assoc,ha,Matrix.mul_one]
    refine (orthogonal_part hp' h hr).trans ?_
    rw [norm_sub_rev,mul_comm (4/3:ℝ)]
    exact mul_le_mul he (stable_left ha (he.trans ht) hq hr) (norm_nonneg _) hn

theorem normalized_distance (ha : Aᴴ*A=1) (hp : A*Aᴴ=P) (hp' : IsProjection P)
    (hn : 0 < N) (he : ‖A-(N:ℂ)⁻¹ • B‖ ≤ η) (ht : η ≤ 1/4)
    (hu : IsUnit (Bᴴ*B).det) : ‖P-columnProjection B‖ ≤ 2*η := by
  let R := (N:ℂ) • ((Bᴴ*B)⁻¹*Bᴴ)
  have hr : ((N:ℂ)⁻¹ • B)*R = columnProjection B := by
    unfold R
    rw [Matrix.smul_mul,Matrix.mul_smul,inv_smul_smul₀ (by positivity : (N:ℂ) ≠ 0),
      ← Matrix.mul_assoc]
    rfl
  exact range_distance ha hp hp' (columnProjection_proj B hu)
    (by rw [Matrix.mul_smul,columnProjection_fix B hu]) hr he ht

end BoundaryDomains.GridCost
