import Theoretical.Bounds.Continuation.UniformStep

/-! # A time step independent of the size of the initial vector -/

noncomputable section
namespace BoundaryDomains.Bounds.Continuation

open Metric Filter Set
open scoped Topology Classical

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {f : X → X} {K : Set X} {a b t h : ℝ} {x : X}

open scoped NNReal

variable {L : ℝ≥0} {A : ℝ → X → X}

omit [NormedSpace ℝ X] in
theorem linear_growth (hl : ∀ t, LipschitzWith L (A t)) (hz : ∀ t, A t 0 = 0)
    (s : ℝ) {y₀ : X} (hy : x ∈ closedBall y₀ ‖y₀‖) :
    ‖A s x‖ ≤ 2 * (L:ℝ) * ‖y₀‖ := by
  have hb := (hl s).dist_le_mul x 0
  rw [hz,dist_zero_right,dist_zero_right] at hb
  have hx : ‖x‖ ≤ ‖y₀‖ + ‖y₀‖ := by
    simpa only [dist_zero_right] using (dist_triangle x y₀ 0).trans
      (add_le_add_left (mem_closedBall.mp hy) (dist y₀ 0))
  exact hb.trans ((mul_le_mul_of_nonneg_left hx L.coe_nonneg).trans (by linarith))

omit [NormedSpace ℝ X] in
theorem picard_window (hl : ∀ t, LipschitzWith L (A t)) (hz : ∀ t, A t 0 = 0)
    (hc : ∀ x, Continuous fun t => A t x) (hh : 0 < h) (hb : 4*(L:ℝ)*h ≤ 1)
    (s : ℝ) (x : X) :
    IsPicardLindelof (fun t => A (s+t)) (tmin := -2*h) (tmax := 2*h)
      ⟨0,by constructor <;> linarith⟩ x ‖x‖₊ 0 (2*L*‖x‖₊) L := by
  refine ⟨fun t _ => (hl _).lipschitzOnWith,
    fun y _ => ((hc y).comp (continuous_const.add continuous_id)).continuousOn,
    fun t _ y hy => ?_,?_⟩
  · simpa using linear_growth hl hz (s+t) hy
  · simp only [sub_zero,zero_sub,neg_mul,neg_neg,max_self,NNReal.coe_mul,NNReal.coe_ofNat,
      NNReal.coe_zero,coe_nnnorm]
    nlinarith [mul_le_mul_of_nonneg_right hb (norm_nonneg x)]

theorem local_linear [CompleteSpace X]
    (hl : ∀ t, LipschitzWith L (A t)) (hz : ∀ t, A t 0 = 0)
    (hc : ∀ x, Continuous fun t => A t x) (hh : 0 < h) (hb : 4*(L:ℝ)*h ≤ 1)
    (s : ℝ) (x : X) :
    ∃ γ : ℝ → X, γ 0 = x ∧ ∀ t ∈ Icc 0 h, HasDerivAt γ (A (s+t) (γ t)) t := by
  obtain ⟨γ,h0,hd⟩ := (picard_window hl hz hc hh hb s x).exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨γ,h0,fun t ht => ?_⟩
  have h₁ : -2*h < t := by linarith [ht.1]
  have h₂ : t < 2*h := by linarith [ht.2]
  exact (hd t ⟨h₁.le,h₂.le⟩).hasDerivAt (Icc_mem_nhds h₁ h₂)

end BoundaryDomains.Bounds.Continuation
