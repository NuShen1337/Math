import Statement.Foundations.FiniteTest.OrderQuery
import Theoretical.Foundations.Tables.Compactness

/-! # A scalar square for the margin above a rational score -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable [Fintype V] {P : Table V d}

theorem margin_sufficient (h : ∀ i, IsProjection (P i)) (hd : 0 < d) {r : ℝ}
    (he : (∑ i, (P i).trace.re) = (d:ℝ) * t + r^2) : t ≤ score P := by
  rw [← traceScore_eq h,traceScore,he,le_div_iff₀ (Nat.cast_pos.mpr hd)]
  nlinarith

theorem margin_exists (h : ∀ i, IsProjection (P i)) (hd : 0 < d) (he : t ≤ score P) :
    ∃ r : ℝ, (∑ i, (P i).trace.re) = (d:ℝ) * t + r^2 := by
  rw [← traceScore_eq h,traceScore,le_div_iff₀ (Nat.cast_pos.mpr hd),mul_comm] at he
  refine ⟨√((∑ i, (P i).trace.re) - (d:ℝ)*t),?_⟩
  rw [Real.sq_sqrt (sub_nonneg.mpr he)]
  ring

end BoundaryDomains.FiniteTest
