import Theoretical.Bounds.SharpCharge.LayerEnvelope
import Paper.Bounds.FlagMotion.JointLogSpread
import Paper.Bounds.LayerPrice.StrictCharge

/-! # From centered logarithms to the relative excess over the initial score -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Matrix Finset Factor Module Inertia Flow
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} [Fintype V] {r : V → ℕ} {E : V → V → Prop}
variable {d n : ℕ} {p w a b L : ℝ} {U : Block ℂ d n} {W : Frames ℂ d r}
variable {H : Square d}

theorem absolute_spread (x : Fin d → ℝ) {R T h : ℝ} (hd : 0 < d)
    (hr : 0 < R) (ht : 0 < T) (hs : (∑ i, (x i)^2) ≤ R*T^2*h) :
    (∑ i, |x i|)/(R*T) ≤ Real.sqrt (h/(R/d)) := by
  have hc : (∑ i, |x i|)^2 ≤ d * ∑ i, (x i)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) (fun i => |x i|)
  apply Real.le_sqrt_of_sq_le
  rw [div_pow,div_le_iff₀ (by positivity)]
  exact (hc.trans (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _))).trans_eq (by
    field_simp)

theorem Trial.fee_deviation [Nonempty V] (v : Trial E)
    (hL : ∀ i, ¬ E i i) (hS : ∀ i j, E i j → E j i) {T : ℝ} (hT : 1 ≤ T) :
    v.penalty T ≤ ((Fintype.card V:ℝ)+1)/2 *
      ((∑ i, |logList (v.positiveMetric T (by linarith)) i-T*score v.initial|) /
        (totalRank v.initial*T)) := by
  have ht : 0 < T := by linarith
  have hp : 0 < parameter V T := lt_of_lt_of_le (by norm_num : (0:ℝ)<4) (parameter_bound hT)
  have hd := v.order_pos
  have ha : 0 ≤ T*score v.initial := by unfold score; positivity
  have he : Flow.volume (metric (v.forward T)) = (v.order:ℝ)*(T*score v.initial) := by
    rw [ambient_volume v.transport ht.le v.proj v.ranks,score]
    field_simp
  have hf := fee_mean hL hS v.ortho (v.positiveMetric T ht.le)
    (above_identity v.solves v.proj v.transport ht.le) hp ha he (Fintype.card V*T)
  rw [v.penalty_eq ht.le,← mul_div_assoc]
  exact div_le_div_of_nonneg_right hf (by positivity)

end BoundaryDomains.Bounds.Budget
