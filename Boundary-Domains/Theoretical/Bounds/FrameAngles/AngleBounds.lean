import Theoretical.Bounds.FrameAngles.InputStretch
import Theoretical.Bounds.FrameAngles.MaximumGap

/-! # Both directed distances for an approximate frame -/

noncomputable section
namespace BoundaryDomains.Bounds.FrameCode

open Matrix GridCost Capacity
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

variable {d r N : ℕ} {P Q : Square d} {A B : Block ℂ d r} {η : ℝ}

theorem two_gaps (ha : Aᴴ*A = 1) (hp : A*Aᴴ = P) (hp' : IsProjection P)
    (hq : IsProjection Q) (hb : Q*B = B) {R : Block ℂ r d} (hr : B*R = Q)
    (he : ‖A-B‖ ≤ η) (ht : η < 1) :
    ‖(1-Q)*P‖ ≤ η ∧ ‖(1-P)*Q‖ ≤ η/(1-η) ∧ ‖P-Q‖ ≤ η/(1-η) := by
  have hn := (norm_nonneg _).trans he
  have h₁ : ‖(1-Q)*P‖ ≤ η := by
    have hc : ‖Aᴴ‖ ≤ 1 := by rw [l2_opNorm_conjTranspose]; exact Bounds.ortho_norm ha
    exact (orthogonal_part hq hb hp).trans ((mul_le_of_le_one_right (norm_nonneg _) hc).trans he)
  have h₂ : ‖(1-P)*Q‖ ≤ η/(1-η) := by
    have h : P*A = A := by rw [← hp,Matrix.mul_assoc,ha,Matrix.mul_one]
    refine (orthogonal_part hp' h hr).trans ?_
    rw [norm_sub_rev,← mul_one_div]
    exact mul_le_mul he (restricted_inverse ha he ht hq hr) (norm_nonneg _) hn
  refine ⟨h₁,h₂,?_⟩
  rw [maximum_gap hp' hq]
  refine max_le (h₁.trans ?_) h₂
  rw [le_div_iff₀ (sub_pos.mpr ht)]
  nlinarith [sq_nonneg η]

theorem normalized_gaps (ha : Aᴴ*A = 1) (hp : A*Aᴴ = P) (hp' : IsProjection P)
    (hn : 0 < N) (he : ‖A - (N:ℂ)⁻¹ • B‖ ≤ η) (ht : η < 1)
    (hu : IsUnit (Bᴴ*B).det) :
    let Q := columnProjection B
    ‖(1-Q)*P‖ ≤ η ∧ ‖(1-P)*Q‖ ≤ η/(1-η) ∧ ‖P-Q‖ ≤ η/(1-η) := by
  let R := (N:ℂ) • ((Bᴴ*B)⁻¹*Bᴴ)
  have hr : ((N:ℂ)⁻¹ • B)*R = columnProjection B := by
    unfold R
    rw [Matrix.smul_mul,Matrix.mul_smul,inv_smul_smul₀ (Nat.cast_ne_zero.mpr hn.ne' : (N:ℂ) ≠ 0),
      ← Matrix.mul_assoc]
    rfl
  exact two_gaps ha hp hp' (columnProjection_proj B hu)
    (by rw [Matrix.mul_smul,columnProjection_fix B hu]) hr he ht

end BoundaryDomains.Bounds.FrameCode
