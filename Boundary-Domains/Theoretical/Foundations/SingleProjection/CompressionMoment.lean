import Theoretical.Foundations.GroupActions.Frobenius
import Theoretical.Foundations.Costs.SupportCut

/-! # The loss of idempotence after compression is bounded by the missing trace -/

noncomputable section
namespace BoundaryDomains.OrderAudit

open Matrix Forms Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {d : ℕ} {P E T : Square d}

theorem compression_positive (hp : IsProjection P) (he : IsProjection E) :
    (E*P*E).PosSemidef ∧ ‖E*P*E‖ ≤ 1 := by
  have h := hp.positive.conjTranspose_mul_mul_same E
  rw [he.hermitian] at h
  refine ⟨h,(l2_opNorm_mul _ _).trans ?_⟩
  have hb := (l2_opNorm_mul E P).trans
    ((mul_le_mul he.norm_le_one hp.norm_le_one (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _))
  exact (mul_le_mul hb he.norm_le_one (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem compression_trace (hp : IsProjection P) (he : IsProjection E) :
    (E*P*E).trace.re = (P*E).trace.re ∧
    (E*P*E).trace.re - trSquare (E*P*E) ≤ (P*(1-E)).trace.re := by
  let A := E*P
  let B := P*E
  have hc : A*B = E*P*E := by
    unfold A B
    rw [← Matrix.mul_assoc,Matrix.mul_assoc E P P,hp.idem]
  have hq : B*A = P*E*P := by
    unfold A B
    rw [← Matrix.mul_assoc,Matrix.mul_assoc P E E,he.idem]
  have hk : trSquare (P*E*P) = trSquare (E*P*E) := by
    rw [trSquare,trSquare,← hc,← hq]
    have ht := trace_mul_comm (B*A*B) A
    simp only [Matrix.mul_assoc] at ht ⊢
    exact congrArg Complex.re ht
  have h1 : (E*P*E).trace = (P*E).trace := by
    rw [Matrix.mul_assoc,trace_mul_comm E,Matrix.mul_assoc,he.idem]
  have h2 : (P*E*P).trace = (P*E).trace := by
    rw [trace_mul_comm,← Matrix.mul_assoc,hp.idem]
  have hh : (P*E*P).IsHermitian :=
    (compression_positive he hp).1.isHermitian
  have hn := trSquare_nonneg ((show P.IsHermitian from hp.hermitian).sub hh)
  rw [trSquare_sub,hk,show trSquare P = P.trace.re by rw [trSquare,hp.idem],
    Forms.tprod,← Matrix.mul_assoc,← Matrix.mul_assoc,hp.idem,h2] at hn
  rw [Matrix.mul_sub,Matrix.mul_one,trace_sub,Complex.sub_re,h1]
  exact ⟨rfl,by linarith⟩

end BoundaryDomains.OrderAudit
