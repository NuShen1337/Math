import Theoretical.Foundations.SingleProjection.CompressionMoment

/-! # The normalized trace is Lipschitz for normalized Frobenius distance -/

noncomputable section
namespace BoundaryDomains.OrderAudit

open Matrix Forms Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {d : ℕ} {P E T : Square d}

theorem trace_change (hp : IsProjection P) (ht : IsProjection T) (hd : 0 < d) :
    |P.trace.re/d - T.trace.re/d| ^ 2 ≤ trSquare (P-T)/d := by
  have h := trace_cauchy ((show P.IsHermitian from hp.hermitian).sub
    (show T.IsHermitian from ht.hermitian)) (show (1:Square d).IsHermitian from
      Matrix.isHermitian_one)
  have hi : trSquare (1:Square d) = d := by simp [trSquare]
  rw [Forms.tprod,Matrix.mul_one,hi,trace_sub,Complex.sub_re] at h
  rw [sq_abs,← sub_div,div_pow,sq (d:ℝ),div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity : 0 < (d:ℝ))).mpr h)
    (Nat.cast_nonneg _)

end BoundaryDomains.OrderAudit
