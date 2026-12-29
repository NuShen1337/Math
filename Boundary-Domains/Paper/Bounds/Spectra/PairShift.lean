import Paper.Bounds.Spectra.FrameInput
import Theoretical.Foundations.Costs.SupportCut

/-! # Replacing an individual edge block by zero -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix Unitary Reduction Factor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Classical ENat

variable {V : Type} {E : V → V → Prop} {F : Coeff}
  {n k m d D : ℕ} {t w x τ : ℝ} {H B : Square n}
  {r : V → ℕ} {e : (Σ v, Fin (r v)) ≃ Fin n}

theorem small_right {P A : Square n} (hp : IsProjection P) (h : A*P = A)
    (hn : ‖A‖ ≤ 1) : Aᴴ*A ≤ P := by
  have hb : Aᴴ*A ≤ 1 := by
    apply (IsSelfAdjoint.le_algebraMap_norm_self _
      (show IsSelfAdjoint (Aᴴ*A) from isHermitian_conjTranspose_mul_self A)).trans
    rw [Algebra.algebraMap_eq_smul_one,l2_opNorm_conjTranspose_mul_self]
    exact (smul_le_smul_of_nonneg_right ((mul_le_of_le_one_right (norm_nonneg _) hn).trans hn)
      zero_le_one).trans_eq (one_smul _ _)
  have hx := star_left_conjugate_le_conjugate hb P
  rw [star_eq_conjTranspose,← Matrix.mul_assoc,Matrix.mul_assoc _ A P,h,← conjTranspose_mul,
    h,Matrix.mul_one,hp.hermitian,hp.idem] at hx
  exact hx

theorem unit_pair {P Q A : Square n} (hp : IsProjection P) (hq : IsProjection Q)
    (hP : P*A = A) (hQ : A*Q = A) (hn : ‖A‖ ≤ 1) : A + Aᴴ ≤ P + Q := by
  have h := (posSemidef_conjTranspose_mul_self (P-A)).nonneg
  have ht := congrArg Matrix.conjTranspose hP
  rw [conjTranspose_mul,hp.hermitian] at ht
  rw [conjTranspose_sub,hp.hermitian,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    hp.idem,hP,ht,show P-A-(Aᴴ-Aᴴ*A) = (P+Aᴴ*A) - (A+Aᴴ) by abel] at h
  exact (sub_nonneg.mp h).trans (add_le_add_right (small_right hq hQ hn) _)

theorem pair_shift {P Q A : Square n} (hp : IsProjection P) (hq : IsProjection Q)
    (hP : P*A = A) (hQ : A*Q = A) (hn : ‖A‖ ≤ w) : A + Aᴴ ≤ w • (P + Q) := by
  have hw := (norm_nonneg _).trans hn
  rcases hw.eq_or_lt with h|h
  · subst w
    rw [norm_le_zero_iff.mp hn,conjTranspose_zero,add_zero,zero_smul]
  have ht : ‖w⁻¹ • A‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h)]
    exact inv_mul_le_one_of_le₀ hn hw
  have he := unit_pair hp hq (by rw [Matrix.mul_smul,hP]) (by rw [Matrix.smul_mul,hQ]) ht
  rw [conjTranspose_smul,star_trivial,← smul_add] at he
  have hx := smul_le_smul_of_nonneg_left he hw
  rwa [smul_inv_smul₀ h.ne'] at hx

end BoundaryDomains.Bounds.Spectral
