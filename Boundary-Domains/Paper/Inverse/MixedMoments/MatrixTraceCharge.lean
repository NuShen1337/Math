import Theoretical.Foundations.Coefficients.ColumnSupport
import Theoretical.Foundations.Costs.SupportBasis
import Theoretical.Inverse.Programs.ProgramEval
import Paper.Inverse.TraceAlgebra.MeanTrace

/-! # Normalized trace charged to the rank of a non-Hermitian matrix -/

noncomputable section
namespace BoundaryDomains.Moment

open scoped Classical

open Matrix Tracial

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {d : ℕ}

theorem dim_trace (A : Square d) : ‖A.trace‖ ≤ ‖A‖ * d := by
  rcases d.eq_zero_or_pos with rfl | h
  · simp [Matrix.trace]
  have hx := mean_norm A
  rwa [mean,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)] at hx

theorem rank_trace (A : Square d) : ‖A.trace‖ ≤ ‖A‖ * A.rank := by
  obtain ⟨P,_,hp,_,_,hfix,_,hr⟩ := Factor.range_matrix (A:=A) (F:=.complex) (fun _ _ => trivial)
  obtain ⟨U,hU,hP⟩ := hp.basis
  have hu := frame_contraction hU
  have ht : (Uᴴ * A * U).trace = A.trace := by rw [trace_mul_cycle,hP,hfix]
  have hn : ‖Uᴴ * A * U‖ ≤ ‖A‖ := by
    refine (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hu).trans ?_)
    refine (l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
    rwa [l2_opNorm_conjTranspose]
  rw [← ht,← hr]
  exact (dim_trace _).trans (mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg _))

theorem rank_mean (A : Square d) : ‖mean A‖ ≤ ‖A‖ * ((A.rank:ℝ) / d) := by
  rw [mean,norm_div,Complex.norm_natCast,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (rank_trace A) (Nat.cast_nonneg _)

end BoundaryDomains.Moment
