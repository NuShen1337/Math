import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Statement.Bounds.EdgeCorrection.EdgeCorrectionData
import Theoretical.Foundations.RankObstruction.Integral

/-! # Support, norm and rank of the row square root -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix Finset Unitary
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {n d k m : ℕ} {X Y Z A H P Q : Square n} {w t : ℝ}

theorem root_nonnegative (B : Block ℂ m k) : 0 ≤ rowRoot B :=
  CFC.sqrt_nonneg _

theorem root_star (B : Block ℂ m k) : (rowRoot B)ᴴ = rowRoot B :=
  (root_nonnegative B).posSemidef.isHermitian.eq

theorem root_square (B : Block ℂ m k) : rowRoot B * rowRoot B = B*Bᴴ :=
  CFC.sqrt_mul_sqrt_self _ (posSemidef_self_mul_conjTranspose B).nonneg

theorem root_gram (B : Block ℂ m k) : (rowRoot B)ᴴ * rowRoot B = B*Bᴴ := by
  rw [root_star,root_square]

theorem root_norm (B : Block ℂ m k) : ‖rowRoot B‖ = ‖B‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [sq,sq,← l2_opNorm_conjTranspose_mul_self,root_gram,
    ← l2_opNorm_conjTranspose B,← l2_opNorm_conjTranspose_mul_self,
    conjTranspose_conjTranspose]

theorem root_rank (B : Block ℂ m k) : (rowRoot B).rank = B.rank := by
  rw [← rank_conjTranspose_mul_self (rowRoot B),root_gram,rank_self_mul_conjTranspose]

theorem root_trace (B : Block ℂ m k) : (rowRoot B).trace.re ≤ (B.rank:ℝ)*‖B‖ := by
  simpa only [root_norm,root_rank] using psd_trace_le_rank_norm
    (root_nonnegative B).posSemidef

theorem root_support {B : Block ℂ n k} (hp : IsProjection P) (hb : P*B = B) :
    P*rowRoot B = rowRoot B ∧ rowRoot B * P = rowRoot B := by
  have he : P*rowRoot B = rowRoot B := by
    rw [← sub_eq_zero]
    have hf : (P-1)*B = 0 := by rw [Matrix.sub_mul,Matrix.one_mul,hb,sub_self]
    have hx : (P-1)*rowRoot B = 0 := by
      rw [← self_mul_conjTranspose_eq_zero,conjTranspose_mul,root_star,
        ← Matrix.mul_assoc,Matrix.mul_assoc (P-1) (rowRoot B),root_square,
        ← Matrix.mul_assoc,hf,Matrix.zero_mul,Matrix.zero_mul]
    simpa only [Matrix.sub_mul,Matrix.one_mul] using hx
  refine ⟨he,?_⟩
  simpa only [conjTranspose_mul,hp.hermitian,root_star] using congrArg conjTranspose he

theorem root_order {B : Block ℂ n k} (hp : IsProjection P) (hb : P*B = B) (hn : ‖B‖ ≤ w) :
    rowRoot B ≤ w • P := by
  obtain ⟨hl,hr⟩ := root_support hp hb
  have hh := (CStarAlgebra.norm_le_iff_le_algebraMap (rowRoot B)
    ((norm_nonneg _).trans hn) (root_nonnegative B)).mp ((root_norm B).le.trans hn)
  have hx := ((sub_nonneg.mpr hh).posSemidef.conjTranspose_mul_mul_same P).nonneg
  rw [Algebra.algebraMap_eq_smul_one,hp.hermitian,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hp.idem,hl,hr,sub_nonneg] at hx
  exact hx

end BoundaryDomains.Bounds.Spectral
