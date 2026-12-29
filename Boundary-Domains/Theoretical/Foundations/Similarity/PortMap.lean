import Theoretical.Foundations.Reader.AxisColumns
import Theoretical.Foundations.Coefficients.EntryAlgebra

/-! # The isometry is obtained by restricting the positive port -/

noncomputable section
namespace BoundaryDomains.Reader

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d m : ℕ} {F : Coeff} {K A B D E U : Square d} {R : Question d}
variable {Z : Answer → Block ℂ d m}

variable {P Q : Square d}

theorem AxisMap.identity (h : IsProjection P) : AxisMap P P P := by
  exact ⟨by rw [h.hermitian,h.idem],by rw [h.hermitian,h.idem],h.idem,h.idem⟩

theorem AxisMap.port_value (h : AxisMap P Q U) (ho : P*Q = 0) :
    (2:ℂ) • (graph P Q U false * P) - P = U := by
  have hv : (P+U)ᴴ*P = P := by
    rw [conjTranspose_add,Matrix.add_mul,h.source_proj.hermitian,h.source_proj.idem,
      (h.cross ho).2,add_zero]
  rw [h.graph_factor]
  change (2:ℂ) • (((2:ℂ)⁻¹ • ((P+U)*(P+U)ᴴ)) * P) - P = U
  rw [Matrix.smul_mul,smul_inv_smul₀ (by norm_num : (2:ℂ) ≠ 0),
    Matrix.mul_assoc,hv,Matrix.add_mul,h.source_proj.idem,h.right,add_sub_cancel_left]

theorem AxisMap.port_field (h : AxisMap P Q U) (ho : P*Q = 0) (hp : Entries F P)
    (hg : Entries F (graph P Q U false)) : Entries F U := by
  rw [← h.port_value ho]
  exact ((hg.mul hp).smul (by simpa using F.rational_scalar 2)).sub hp

theorem AxisMap.corner_eq (h : AxisMap P Q U) (ho : P*Q = 0)
    (hw : IsProjection K) (he : graph P Q U true * K = 0) :
    K*Q*K = K*P*K := by
  have ht := (h.graph_zero ho true K).mp he
  simp only [flip,ite_true,Matrix.neg_mul,neg_neg] at ht
  have hv := congrArg (fun X : Square d => Xᴴ*X) ht
  have hq := h.adjoint.source_proj
  simp only [conjTranspose_mul,hw.hermitian,hq.hermitian] at hv
  rwa [← Matrix.mul_assoc,Matrix.mul_assoc K Q,hq.idem,
    ← Matrix.mul_assoc _ U K,Matrix.mul_assoc K Uᴴ,h.source] at hv

end BoundaryDomains.Reader
