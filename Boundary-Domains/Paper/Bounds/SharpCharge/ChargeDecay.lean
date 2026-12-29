import Paper.Bounds.SharpCharge.SharpFeeIntegral

/-! # The dimension-free decay estimate for the positive-inertia charge -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Matrix Finset Factor Module Inertia Flow
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} [Fintype V] {r : V → ℕ} {E : V → V → Prop}
variable {d n : ℕ} {p w a b L : ℝ} {U : Block ℂ d n} {W : Frames ℂ d r}
variable {H : Square d}

theorem Trial.sharp_decay [Nonempty V] (v : Trial E)
    (hL : ∀ i, ¬ E i i) (hS : ∀ i j, E i j → E j i) {T : ℝ} (hT : 1 ≤ T) :
    v.penalty T ≤ ((Fintype.card V:ℝ)+1)/2 *
      Real.sqrt ((average v.initial v.path T-score v.initial)/score v.initial) := by
  have ht : 0 < T := by linarith
  have hs := log_spread v.solves v.proj v.ranks v.transport v.positive v.order_pos ht
  apply (v.fee_deviation hL hS hT).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact absolute_spread _ v.order_pos (by exact_mod_cast v.positive) ht hs

end BoundaryDomains.Bounds.Budget
