import Theoretical.Foundations.SingleProjection.CompressionMoment
import Theoretical.Foundations.HermitianForms.DiagonalMetric

/-! # The half-threshold projection and a bounded-support factorization -/

noncomputable section
namespace BoundaryDomains.OrderAudit

open Matrix Forms Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {d : ℕ} {P E T : Square d}

theorem half_error_scalar {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1) :
    let y : ℝ := if x < 1/2 then 0 else 1
    x+y-2*(x*y) ≤ 2*(x-x*x) := by
  dsimp
  split
  · rename_i h
    nlinarith [mul_nonneg hx (show 0 ≤ 1-2*x by linarith)]
  · rename_i h
    nlinarith [mul_nonneg (show 0 ≤ 1-x by linarith) (show 0 ≤ 2*x-1 by linarith)]

theorem half_projection [NeZero d] {C : Square d} (hc : C.PosSemidef) (hn : ‖C‖ ≤ 1) :
    let a := hc.isHermitian.eigenvalues
    let T := resolve hc.isHermitian.eigenvectorUnitary (fun i => if a i < 1/2 then 0 else 1)
    IsProjection T ∧ (∃ M : Square d, C*M = T) ∧
      C.trace.re+T.trace.re-2*(C*T).trace.re ≤ 2*(C.trace.re-trSquare C) := by
  intro a T
  let U := hc.isHermitian.eigenvectorUnitary
  let b (i : Fin d) : ℝ := if a i < 1/2 then 0 else 1
  have he : C = resolve U a := hc.isHermitian.spectral_theorem
  have ht : T = resolve U b := rfl
  refine ⟨⟨resolve_star _ b,?_⟩,?_,?_⟩
  · rw [ht,resolve_mul]
    congr 1
    funext i
    unfold b
    split <;> norm_num
  · refine ⟨resolve U (fun i => if a i < 1/2 then 0 else (a i)⁻¹),?_⟩
    rw [ht,he,resolve_mul]
    congr 1
    funext i
    unfold b
    split
    · exact mul_zero _
    · exact mul_inv_cancel₀ (by linarith)
  · have hh (i : Fin d) : a i + b i - 2*(a i*b i) ≤ 2*(a i-a i*a i) := by
      have hl : 0 ≤ a i := hc.eigenvalues_nonneg i
      have hu : ‖a i‖ ≤ ‖C‖ :=
        spectrum.norm_le_norm_of_mem (hc.isHermitian.eigenvalues_mem_spectrum_real i)
      rw [Real.norm_eq_abs,abs_of_nonneg hl] at hu
      exact half_error_scalar hl (hu.trans hn)
    rw [ht,trSquare,he,resolve_mul,resolve_mul]
    simp only [resolve_trace]
    simpa only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
      using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hh i)

end BoundaryDomains.OrderAudit
