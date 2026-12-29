import Theoretical.Inverse.TraceConvergence.TraceProducts

/-! # Operator Cauchy sequences and their trace limits -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ}
  {X Y : ℕ → R} {A B : R}

theorem FiniteFactor.bounded_limit (F : FiniteFactor τ) {r : ℝ}
    (hr : 0 < r) (hb : ∀ i, leftNorm τ (X i) ≤ r)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N, lengthTwo τ (X i-X j) < ε) :
    ∃ A, LimitTwo τ X A := by
  let z : ℂ := (r : ℂ)⁻¹
  have hz : ‖z‖ = r⁻¹ := by simp [z,abs_of_pos hr]
  have hb' (n : ℕ) : InBall τ (z • X n) := by
    rw [← F.leftNorm_ball]
    apply (F.leftNorm_scale _ _).trans
    rw [hz,inv_mul_le_iff₀ hr,mul_one]
    exact hb n
  have hc' : TwoCauchy τ (fun n => z • X n) := by
    apply F.length_cauchy
    intro ε he
    obtain ⟨N,hN⟩ := hc _ (mul_pos hr he)
    refine ⟨N,fun i hi j hj => ?_⟩
    rw [← smul_sub,F.length_scale,hz,inv_mul_lt_iff₀ hr]
    exact hN i hi j hj
  obtain ⟨A,_,ha⟩ := F.ball_limit hb' hc'
  have hn : z ≠ 0 := by unfold z; positivity
  exact ⟨z⁻¹ • A,by simpa only [inv_smul_smul₀ hn] using ha.scale F z⁻¹⟩

theorem FiniteFactor.operator_limit (F : FiniteFactor τ) {r : ℝ}
    (hr : 0 < r) (hb : ∀ i, leftNorm τ (X i) ≤ r)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N, leftNorm τ (X i-X j) < ε) :
    ∃ A, Tendsto (fun i => leftNorm τ (X i-A)) atTop (𝓝 0) := by
  obtain ⟨A,ha⟩ := F.bounded_limit hr hb fun ε he => by
    obtain ⟨M,hM⟩ := hc _ he
    exact ⟨M,fun i hi j hj => (F.length_le_leftNorm _).trans_lt (hM i hi j hj)⟩
  refine ⟨A,Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  obtain ⟨M,hM⟩ := hc _ (half_pos he)
  filter_upwards [eventually_ge_atTop M] with i hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (F.leftNorm_nonneg _)]
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply ((F.limit_const (X i)).sub F ha).bound F (half_pos he).le
  filter_upwards [eventually_ge_atTop M] with j hj
  exact (hM i hi j hj).le

end BoundaryDomains.Tracial
