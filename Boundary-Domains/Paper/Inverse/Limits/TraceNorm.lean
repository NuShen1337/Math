import Theoretical.Inverse.Programs.TraceThreshold
import Theoretical.Inverse.Spectra.SpectralOrder
import Paper.Foundations.Packing.GameTrace

/-! # Multiplication estimates in the normalized trace -/

noncomputable section
namespace BoundaryDomains.Program

open Filter Topology Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {V J : Type*} {d : ℕ} {z t : ℝ} {A P Q R : Square d}

theorem hs_op (hd : 0 < d) (h : ‖A‖ ≤ t) : hsSquare A ≤ t^2 := by
  rw [hsSquare,div_le_iff₀ (by positivity : (0:ℝ) < d),mul_comm]
  exact norm_trace_bound h

theorem hs_adj (A : Square d) : hsSquare Aᴴ = hsSquare A := by
  rw [hsSquare,conjTranspose_conjTranspose,trace_mul_comm,hsSquare]

theorem hs_left (A B : Square d) : hsSquare (A*B) ≤ ‖A‖^2 * hsSquare B := by
  have h := IsSelfAdjoint.le_algebraMap_norm_self (Aᴴ*A)
    (show IsSelfAdjoint (Aᴴ*A) from isHermitian_conjTranspose_mul_self A)
  rw [Algebra.algebraMap_eq_smul_one,l2_opNorm_conjTranspose_mul_self,← sq] at h
  have ht := ((Matrix.le_iff.mp h).conjTranspose_mul_mul_same B).trace_nonneg
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
    trace_sub,trace_smul,← Matrix.mul_assoc,Matrix.mul_assoc Bᴴ Aᴴ] at ht
  have he := (Complex.le_def.mp (sub_nonneg.mp ht)).1
  rw [hsSquare,hsSquare,← mul_div_assoc,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Aᴴ]
  exact div_le_div_of_nonneg_right (by
    simpa only [Matrix.mul_assoc,Complex.real_smul, Complex.re_ofReal_mul] using he) (Nat.cast_nonneg _)

theorem hs_right (A B : Square d) : hsSquare (A*B) ≤ ‖B‖^2 * hsSquare A := by
  rw [← hs_adj,conjTranspose_mul]
  have h := hs_left Bᴴ Aᴴ
  rwa [l2_opNorm_conjTranspose,hs_adj] at h

theorem hs_left_le {B : Square d} (h : ‖A‖ ≤ 1) :
    hsSquare (A*B) ≤ hsSquare B := by
  exact (hs_left A B).trans (mul_le_of_le_one_left (hs_nonneg _)
    (by nlinarith [norm_nonneg A]))

theorem hs_right_le {B : Square d} (h : ‖B‖ ≤ 1) :
    hsSquare (A*B) ≤ hsSquare A := by
  exact (hs_right A B).trans (mul_le_of_le_one_left (hs_nonneg _)
    (by nlinarith [norm_nonneg B]))

theorem hs_sum_le (A B : Square d) :
    hsSquare (A+B) ≤ 2*hsSquare A + 2*hsSquare B := by
  have h := hs_nonneg (A-B)
  simp only [hsSquare,conjTranspose_add,conjTranspose_sub,Matrix.add_mul,Matrix.mul_add,
    Matrix.mul_sub,Matrix.sub_mul,trace_add,trace_sub,Complex.add_re,Complex.sub_re,
    add_div,sub_div] at h ⊢
  linarith

theorem hs_projection (hp : IsProjection P) :
    hsSquare P = (P.rank:ℝ)/d := by
  rw [hsSquare,hp.hermitian,hp.idem,hp.trace_eq_rank,Complex.natCast_re]

end BoundaryDomains.Program
