import Paper.Bounds.StackedInputs.ProjectedIndex
import Paper.Bounds.StackedInputs.ScaledIdentity

/-! # Average costs for an idempotent and a coordinate scaling -/

noncomputable section
namespace BoundaryDomains.Bounds.LocalIndex

open Finset Matrix
open scoped Classical

variable {d p r : ℕ}

open Filter Topology

theorem iterate_zero (P : Block ℚ d d) (hP : P*P = P) (p : ℕ) [Fact p.Prime] :
    (∀ j : ℕ, 0 < j → P^j = P) ∧
    Tendsto (fun j : ℕ => (length (P^j) p:ℝ)/j) atTop (𝓝 0) := by
  have he (j : ℕ) (hj : 0 < j) : P^j = P := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases h : j = 0
      · simp [h]
      rw [pow_succ,ih (by omega),hP]
  refine ⟨he,?_⟩
  have ht : Tendsto (fun j : ℕ => (length P p:ℝ)/j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with j hj
  rw [he j hj]

theorem iterate_positive (p : ℕ) [Fact p.Prime] (hd : 0 < d) :
    Tendsto (fun j : ℕ => (length (((p:ℚ)⁻¹ • (1 : Block ℚ d d))^j) p:ℝ)/j)
      atTop (𝓝 (d:ℝ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with j hj
  rw [scalar_cost p hd,Nat.cast_mul,mul_div_cancel_right₀ _ (by positivity : (j:ℝ) ≠ 0)]

end BoundaryDomains.Bounds.LocalIndex
