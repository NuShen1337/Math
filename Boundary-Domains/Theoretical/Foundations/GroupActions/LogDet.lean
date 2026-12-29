import Theoretical.Foundations.HermitianForms.DiagonalMetric
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Logarithmic determinant in the cone of positive forms -/

noncomputable section
namespace BoundaryDomains.Forms

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
open RankCost

variable {d : ℕ}

theorem logDet_one : logDet (1 : Sq d) = 0 := by
  simp [logDet]

theorem logDet_mul {A B : Sq d} (hA : IsUnit A) (hB : IsUnit B) :
    logDet (A*B) = logDet A + logDet B := by
  have ha := ((isUnit_iff_isUnit_det _).mp hA).ne_zero
  have hb := ((isUnit_iff_isUnit_det _).mp hB).ne_zero
  rw [logDet,det_mul,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb)]
  rfl

theorem logDet_congr {J A : Sq d} (hJ : IsUnit J) (hA : A.PosDef) :
    logDet (Jᴴ*A*J) = logDet A + 2*logDet J := by
  have hK := (isUnit_conjTranspose _).mpr hJ
  have he : logDet Jᴴ = logDet J := by rw [logDet,det_conjTranspose,norm_star]; rfl
  rw [logDet_mul (hK.mul hA.isUnit) hJ,logDet_mul hK hA.isUnit,he]
  ring

theorem resolve_logDet (U : Frame d) {a : Fin d → ℝ} (ha : ∀ k, 0 < a k) :
    logDet (resolve U a) = ∑ k, Real.log (a k) := by
  have h : (U : Sq d)ᴴ.det * (U : Sq d).det = 1 := by
    rw [← det_mul,frame_cancel U,det_one]
  rw [logDet,resolve,det_mul,det_mul,mul_comm _ (U : Sq d)ᴴ.det,← mul_assoc,h,one_mul,
    det_diagonal,← Complex.ofReal_prod,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (prod_pos (fun k _ => ha k)),Real.log_prod (fun k _ => (ha k).ne')]

theorem logDet_add_nonneg {A : Sq d} (hA : A.PosDef) : 0 ≤ logDet (1+A) := by
  have ha : A = resolve hA.1.eigenvectorUnitary hA.1.eigenvalues := hA.1.spectral_theorem
  rw [ha,← resolve_one hA.1.eigenvectorUnitary,resolve_add,resolve_logDet _ (fun k => by
    linarith [hA.eigenvalues_pos k])]
  exact sum_nonneg fun k _ => Real.log_nonneg (by linarith [hA.eigenvalues_pos k])

theorem logDet_mono_add {A B : Sq d} (hA : A.PosDef) (hB : B.PosDef) :
    logDet A ≤ logDet (A+B) := by
  obtain ⟨J,hJ,he⟩ := congruence_normalizer hA
  have h := logDet_add_nonneg (hB.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hJ))
  rw [← he,← add_mul,← mul_add,logDet_congr hJ (hA.add hB)] at h
  have h0 := logDet_congr hJ hA
  rw [he,logDet_one] at h0
  linarith

theorem pairLoss_nonneg {A B : Sq d} (hA : A.PosDef) (hB : B.PosDef) :
    0 ≤ pairLoss A B := by
  have h := logDet_mono_add hB hA
  rw [add_comm] at h
  unfold pairLoss
  linarith [logDet_mono_add hA hB]

theorem pairLoss_congr {J A B : Sq d} (hJ : IsUnit J) (hA : A.PosDef) (hB : B.PosDef) :
    pairLoss (Jᴴ*A*J) (Jᴴ*B*J) = pairLoss A B := by
  unfold pairLoss
  rw [← add_mul,← mul_add,logDet_congr hJ (hA.add hB),logDet_congr hJ hA,logDet_congr hJ hB]
  ring

theorem logDet_upper {A : Sq d} (hA : A.PosDef) :
    logDet A ≤ (A-1).trace.re := by
  have ha : A = resolve hA.1.eigenvectorUnitary hA.1.eigenvalues := hA.1.spectral_theorem
  rw [ha,resolve_logDet _ hA.eigenvalues_pos,← resolve_one hA.1.eigenvectorUnitary,resolve_sub,
    resolve_trace]
  exact sum_le_sum fun k _ => Real.log_le_sub_one_of_pos (hA.eigenvalues_pos k)

theorem logDet_tangent {A B : Sq d} (hA : A.PosDef) (hB : B.PosDef) :
    logDet B - logDet A ≤ ((B-A)*A⁻¹).trace.re := by
  obtain ⟨J,hJ,he⟩ := congruence_normalizer hA
  have h0 := logDet_congr hJ hA
  rw [he,logDet_one] at h0
  have h := logDet_upper (hB.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hJ))
  rw [logDet_congr hJ hB,← he,← sub_mul,← mul_sub] at h
  have ht := transport_ratio hJ (B-A) A
  rw [he,Matrix.inv_eq_right_inv (Matrix.one_mul (1 : Sq d)),Matrix.mul_one] at ht
  rw [ht,trace_mul_cycle,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _
    ((isUnit_iff_isUnit_det _).mp ((isUnit_conjTranspose _).mpr hJ)),Matrix.one_mul] at h
  linarith

end BoundaryDomains.Forms
