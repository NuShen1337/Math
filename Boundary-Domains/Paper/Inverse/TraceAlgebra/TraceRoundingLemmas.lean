import Paper.Inverse.TraceAlgebra.TraceProduct
import Theoretical.Inverse.Estimates.GaugePolar

/-! # Rounding at one half and completing the polar factor at each order -/

noncomputable section
namespace BoundaryDomains.Tracial

open Filter Topology Matrix Program
open scoped Matrix.Norms.L2Operator
variable {V J : Type*} {ω : Filter ℕ}

open Forms
variable {d : ℕ}

theorem round_half (x : ℝ) :
    (x - (if x < 1/2 then 0 else 1))^2 ≤ 4*(x*x-x)^2 := by
  split
  · rename_i h
    have hb : 1 ≤ 4*(x-1)^2 := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg x)]
  · rename_i h
    have hb : 1 ≤ 4*x^2 := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg (x-1))]

theorem resolve_hs (U : Frame d) (a : Fin d → ℝ) :
    hsSquare (resolve U a) = (∑ i, (a i)^2)/d := by
  rw [hsSquare,resolve_star,resolve_mul,resolve_trace]
  simp only [sq]

theorem round_selfadjoint {A : Square d} (hA : Aᴴ = A) :
    ∃ P : Square d, IsProjection P ∧
      hsSquare (A-P) ≤ 4 * hsSquare (A*A-A) := by
  have h : A.IsHermitian := hA
  let a := h.eigenvalues
  let U := h.eigenvectorUnitary
  let p (i : Fin d) : ℝ := if a i < 1/2 then 0 else 1
  have he : A = resolve U a := h.spectral_theorem
  have hp : IsProjection (resolve U p) := by
    refine ⟨resolve_star _ _,?_⟩
    rw [resolve_mul]
    congr 1
    funext i
    unfold p
    split <;> norm_num
  refine ⟨_,hp,?_⟩
  rw [he,resolve_sub,resolve_mul,resolve_sub,resolve_hs,resolve_hs,← mul_div_assoc,
    Finset.mul_sum]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => round_half (a i))
    (Nat.cast_nonneg _)

theorem round_unitary (A : Square d) :
    ∃ U : Square d, U ∈ unitary (Square d) ∧
      hsSquare (A-U) ≤ hsSquare (Aᴴ*A-1) := by
  obtain ⟨V,R,hr,he⟩ := Gauge.polar_factors A
  exact ⟨V.val,V.property,by rw [he]; exact (hs_right_le hr).trans (hs_left_le (Gauge.unitary_bound V))⟩

end BoundaryDomains.Tracial
