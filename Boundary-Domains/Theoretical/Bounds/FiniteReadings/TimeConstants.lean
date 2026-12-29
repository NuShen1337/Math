import Theoretical.Bounds.Observation.TrialData

/-! # Explicit square-root estimates for the finite-time remainder -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Matrix Flow Spectral
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} [Fintype V] {E : V → V → Prop} {T : ℝ}

theorem sqrt_linear (hT : 1 ≤ T) : Real.sqrt T ≤ T := by
  exact Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩

theorem delta_upper (V : Type) [Fintype V] (hT : 1 ≤ T) :
    delta V T ≤ (1+2*Real.sqrt (1+5*(Fintype.card V:ℝ)^2))/Real.sqrt T := by
  let n := (Fintype.card V:ℝ)
  have ht : 0 < T := by linarith
  have hr : 1 ≤ Real.sqrt T := by simpa using Real.sqrt_le_sqrt hT
  have hu : 0 < 1+5*n^2*T := by positivity
  have hx := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hu)
  rw [Real.log_sqrt hu.le] at hx
  have hm := Real.sqrt_le_sqrt (show 1+5*n^2*T ≤ (1+5*n^2)*T by linarith)
  rw [Real.sqrt_mul (by positivity)] at hm
  have h : 1+Real.log (1+5*n^2*T) ≤ (1+2*Real.sqrt (1+5*n^2))*Real.sqrt T := by
    linarith
  apply (div_le_div_of_nonneg_right h ht.le).trans_eq
  rw [div_eq_div_iff ht.ne' (Real.sqrt_pos.mpr ht).ne',mul_assoc,Real.mul_self_sqrt ht.le]

end BoundaryDomains.Bounds.Budget
