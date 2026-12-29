import Paper.Inverse.FiniteTrace.LeftAction

/-! # Continuity of bounded multiplications and fixed trace pairings -/

noncomputable section
namespace BoundaryDomains.Tracial

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V J I : Type} {w : Ultrafilter ℕ} {d k m n : ℕ}
  {A B C : SeqMat} {x y z : ℝ}

theorem two_left_limit (A : Product w) {X : ℕ → Product w}
    (hx : Tendsto (fun i => squareTwo (tau w) (X i)) atTop (𝓝 0)) :
    Tendsto (fun i => squareTwo (tau w) (A*X i)) atTop (𝓝 0) := by
  obtain ⟨c,hc⟩ := left_bounded w A
  exact squeeze_zero (fun i => positive_trace w _) (fun i => hc (X i))
    (by simpa only [mul_zero] using hx.const_mul c)

theorem two_right_limit (A : Product w) {X : ℕ → Product w}
    (hx : Tendsto (fun i => squareTwo (tau w) (X i)) atTop (𝓝 0)) :
    Tendsto (fun i => squareTwo (tau w) (X i*A)) atTop (𝓝 0) := by
  obtain ⟨c,hc⟩ := right_bounded w A
  exact squeeze_zero (fun i => positive_trace w _) (fun i => hc (X i))
    (by simpa only [mul_zero] using hx.const_mul c)

theorem trace_vanishes {X : ℕ → Product w}
    (hx : Tendsto (fun i => squareTwo (tau w) (X i)) atTop (𝓝 0)) :
    Tendsto (fun i => tau w (X i)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun i => norm_nonneg _) (fun i => Real.le_sqrt_of_sq_le
    (trace_dominated w (X i))) (by simpa only [Real.sqrt_zero] using hx.sqrt)

end BoundaryDomains.Tracial
