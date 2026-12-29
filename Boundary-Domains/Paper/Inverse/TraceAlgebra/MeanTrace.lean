import Statement.Inverse.Construction.BoundedData
import Paper.Inverse.Limits.TraceNorm
import Mathlib.Algebra.Order.Chebyshev

/-! # Continuity of normalized matrix trace for the quotient relation -/

noncomputable section
namespace BoundaryDomains.Tracial

open Filter Topology Matrix Program
open scoped Matrix.Norms.L2Operator
variable {V J : Type*} {ω : Filter ℕ}

variable {d : ℕ}

def mean (A : Square d) : ℂ := A.trace/d

theorem column_energy (A : Square d) :
    (Aᴴ*A).trace.re = ∑ i, ∑ j, ‖A j i‖^2 := by
  simp only [Matrix.trace,Complex.re_sum,diag_apply,mul_apply,conjTranspose_apply,
    Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]

theorem mean_bound (A : Square d) : ‖mean A‖^2 ≤ hsSquare A := by
  have h : ‖A.trace‖^2 ≤ (d:ℝ) * (Aᴴ*A).trace.re := by
    rw [column_energy]
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ (fun i => A i i)) 2).trans
    apply (sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun i => ‖A i i‖)).trans
    rw [Finset.card_univ,Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
      Finset.single_le_sum (f:=fun j => ‖A j i‖^2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)) (Nat.cast_nonneg _)
  rw [mean,norm_div,Complex.norm_natCast,div_pow,hsSquare]
  by_cases hd : d=0
  · simp [hd]
  have hp : (0:ℝ) < d := by positivity
  rw [div_le_div_iff₀ (by positivity) hp]
  nlinarith [mul_le_mul_of_nonneg_right h hp.le]

theorem mean_norm (A : Square d) : ‖mean A‖ ≤ ‖A‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rcases d.eq_zero_or_pos with h|h
  · simp [mean,h]
  exact (mean_bound A).trans (hs_op h le_rfl)

theorem mean_sub (A B : Square d) : mean (A-B) = mean A - mean B := by
  rw [mean,mean,mean,trace_sub,sub_div]

theorem mean_projection {P : Square d} (hp : IsProjection P) :
    mean P = (((P.rank:ℝ)/d : ℝ):ℂ) := by
  simp [mean,hp.trace_eq_rank]

theorem null.mean_limit {A : SeqMat} (ha : null ω A) :
    Tendsto (fun n => mean (A.val n)) ω (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  unfold null at ha
  have hu := ha.sqrt
  rw [Real.sqrt_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => norm_nonneg _) fun n => Real.le_sqrt_of_sq_le (mean_bound _)

end BoundaryDomains.Tracial
