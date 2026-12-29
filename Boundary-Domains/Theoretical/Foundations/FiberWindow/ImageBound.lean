import Theoretical.Foundations.FiberWindow.ImageEntries
import Theoretical.Foundations.Corners.JoinTables

/-! # The sharp loss in a test against one projected block -/

noncomputable section
namespace BoundaryDomains.Flips

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
variable {d n L : ℕ} {z t : ℝ} {F : Coeff} {A B P Q : Square d}

open Saturation

theorem removed_test (hp : IsProjection P) (hb : IsProjection B) (hz : 0 ≤ z)
    (ht : 0 ≤ t) (h : ‖B*P‖ ≤ z) (ha : ‖P*A‖^2 ≤ t) (ha' : ‖B*A‖^2 ≤ t) :
    ‖P*((1-B)*A)‖^2 ≤ (1+z)^2*t := by
  rw [norm_reverse hb hp] at h
  have h₁ : ‖P*A‖ ≤ Real.sqrt t := (Real.le_sqrt (norm_nonneg _) ht).mpr ha
  have h₂ : ‖B*A‖ ≤ Real.sqrt t := (Real.le_sqrt (norm_nonneg _) ht).mpr ha'
  have h₃ : ‖P*(B*A)‖ ≤ z * Real.sqrt t := by
    have he : P*B*(B*A) = P*(B*A) := by
      rw [Matrix.mul_assoc,← Matrix.mul_assoc B,hb.idem]
    exact he ▸ (norm_mul_le (P*B) (B*A)).trans
      (mul_le_mul h h₂ (norm_nonneg _) hz)
  have hs : ‖P*((1-B)*A)‖ ≤ (1+z) * Real.sqrt t := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,add_mul,one_mul]
    exact (norm_sub_le _ _).trans (add_le_add h₁ h₃)
  simpa only [mul_pow,Real.sq_sqrt ht] using pow_le_pow_left₀ (norm_nonneg _) hs 2

theorem image_test (h : ImageOf B P Q z) (hp : IsProjection P) (hb : IsProjection B)
    (hz : 0 ≤ z) (hu : z < 1) (ht : 0 ≤ t)
    (ha : ‖P*A‖^2 ≤ t) (ha' : ‖B*A‖^2 ≤ t) :
    ‖Q*A‖^2 ≤ (1+z)*t/(1-z) := by
  obtain ⟨X,hx,hy,hl⟩ := h.lift
  have h₁ : Xᴴ*P = Xᴴ := by
    have he := congrArg Matrix.conjTranspose hx
    rwa [conjTranspose_mul,hp.hermitian] at he
  have he : Xᴴ*(P*((1-B)*A)) = Q*A := by
    rw [← Matrix.mul_assoc,h₁,← Matrix.mul_assoc,← (Residual.complement hb).hermitian,
      ← conjTranspose_mul,hy,h.proj.hermitian]
  have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_mul_le Xᴴ (P*((1-B)*A))) 2
  rw [he,mul_pow,l2_opNorm_conjTranspose] at hh
  have hz' : 0 < 1-z^2 := by nlinarith
  have hi := mul_le_mul_of_nonneg_left hh hz'.le
  rw [← mul_assoc] at hi
  have h₂ := (hi.trans (mul_le_of_le_one_left (sq_nonneg _) hl)).trans
    (removed_test hp hb hz ht h.defect ha ha')
  rw [le_div_iff₀ (sub_pos.mpr hu)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+z)
  linarith only [h₂]

end BoundaryDomains.Flips
