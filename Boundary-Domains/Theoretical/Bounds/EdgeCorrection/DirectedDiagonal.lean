import Theoretical.Bounds.LayerPrice.NaturalScale
import Theoretical.Bounds.EdgeCorrection.EdgeRoot
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-! # The inverse square root preserves cells and is a contraction -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix Finset Reduction Factor Unitary
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {n d k m : ℕ} {X Y Z A H P Q : Square n} {w t : ℝ}

theorem normalize_star (X : Square n) : (normalizer X)ᴴ = normalizer X := by
  rw [normalizer,conjTranspose_nonsing_inv,(CFC.sqrt_nonneg _).posSemidef.isHermitian.eq]

theorem normalize_eq_one (h : 0 ≤ X) :
    normalizer X * (1+X) * normalizer X = 1 := by
  have ha := Matrix.PosDef.one.add_posSemidef h.posSemidef
  have he := (Budget.gram_scale ha.posSemidef ((isUnit_iff_isUnit_det _).mp ha.isUnit)).1
  change (normalizer X)ᴴ * (1+X) * normalizer X = 1 at he
  rw [normalize_star] at he
  exact he

theorem normalize_commute (h : 0 ≤ X) (hc : P * X = X * P) :
    P * normalizer X = normalizer X * P := by
  have hd := Matrix.PosDef.one.add_posSemidef h.posSemidef
  have hm : Commute (1+X) P := by
    show (1+X)*P = P*(1+X)
    rw [Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,hc]
  have he : CFC.sqrt (1+X) * P = P * CFC.sqrt (1+X) := by
    rw [CFC.sqrt_eq_cfc]
    exact (hm.cfc_nnreal NNReal.sqrt).eq
  have hu : IsUnit (CFC.sqrt (1+X)).det := by
    have h' := (isUnit_iff_isUnit_det _).mp hd.isUnit
    have hv := congrArg Matrix.det (CFC.sqrt_mul_sqrt_self _ hd.posSemidef.nonneg)
    rw [Matrix.det_mul] at hv
    rw [← hv] at h'
    exact isUnit_of_mul_isUnit_left h'
  unfold normalizer
  calc
    _ = (CFC.sqrt (1+X))⁻¹ * CFC.sqrt (1+X) * P * (CFC.sqrt (1+X))⁻¹ := by
      rw [nonsing_inv_mul _ hu,Matrix.one_mul]
    _ = _ := by
      rw [Matrix.mul_assoc _ (CFC.sqrt (1+X)) P,he,← Matrix.mul_assoc,
        Matrix.mul_assoc _ (CFC.sqrt (1+X)) _,mul_nonsing_inv _ hu,Matrix.mul_one]

theorem normalize_contraction (h : 0 ≤ X) : ‖normalizer X‖ ≤ 1 := by
  have h₁ := normalize_eq_one h
  rw [Matrix.mul_add,Matrix.mul_one,Matrix.add_mul] at h₁
  have hp := (h.posSemidef.conjTranspose_mul_mul_same (normalizer X)).nonneg
  rw [normalize_star] at hp
  have h₂ : (normalizer X)ᴴ * normalizer X ≤ 1 := by
    rw [normalize_star]
    exact (le_add_of_nonneg_right hp).trans h₁.le
  have h₃ := CStarAlgebra.norm_le_norm_of_le_of_nonneg h₂
    (posSemidef_conjTranspose_mul_self _).nonneg
  rw [l2_opNorm_conjTranspose_mul_self] at h₃
  have h₄ := h₃.trans (frame_contraction (A:=(1 : Square n)) (by simp))
  nlinarith

end BoundaryDomains.Bounds.Spectral
