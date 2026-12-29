import Paper.Inverse.MixedMoments.MatrixTraceCharge
import Theoretical.Inverse.TraceNormalization.UniformEstimates
import Statement.Inverse.MatrixDiagrams.TraceRealization
import Theoretical.Inverse.RankIdeal.RankStar

/-! # The rank ideal is trace-null and Hilbert–Schmidt-null on bounded rows -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Filter Topology Program Tracial
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {D : Tower} {A B : D.Rows} {w : ℂ}
variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ} {φ : R →+* D.Space}

theorem controlled_mean_limit (ha : D.controlled A) :
    ∃ z : ℂ, Tendsto (fun i => mean (A i)) (D.ω : Filter D.index) (𝓝 z) := by
  obtain ⟨b,hb⟩ := ha
  have hm : Metric.closedBall (0:ℂ) b ∈ Ultrafilter.map (fun i => mean (A i)) D.ω := by
    apply Ultrafilter.mem_map.mpr
    apply Filter.mem_of_superset Filter.univ_mem
    intro i _
    exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (mean_norm _).trans (hb i))
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall (0:ℂ) b).ultrafilter_le_nhds' _ hm
  exact ⟨z,by rwa [Ultrafilter.coe_map] at hz⟩

theorem controlled_null_mean (ha : D.controlled A) (h : D.null A) :
    Tendsto (fun i => mean (A i)) (D.ω : Filter D.index) (𝓝 0) := by
  obtain ⟨b,hb⟩ := ha
  unfold Tower.null at h
  have ht := h.const_mul b
  rw [mul_zero] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => norm_nonneg _) fun i => ?_
  exact (Moment.rank_mean (A i)).trans (mul_le_mul_of_nonneg_right (hb i) (by positivity))

theorem controlled_mean_congr (ha : D.controlled A) (hb : D.controlled B)
    (he : D.reduce A = D.reduce B)
    (h : Tendsto (fun i => mean (A i)) (D.ω : Filter D.index) (𝓝 w)) :
    Tendsto (fun i => mean (B i)) (D.ω : Filter D.index) (𝓝 w) := by
  have hl := h.sub (controlled_null_mean (ha.sub hb) ((reduce_eq _ _ _).mp he))
  simpa only [Pi.sub_apply,mean_sub,sub_sub_cancel,sub_zero] using hl

theorem hs_mean_re {d : ℕ} (U : Square d) : hsSquare U = (mean (Uᴴ * U)).re := by
  rw [mean,← Complex.ofReal_natCast,Complex.div_ofReal_re,hsSquare]

theorem controlled_negligible (ha : D.controlled A) (h : D.null A) :
    negligible D.ω (D := D.ord) A := by
  have ht := controlled_null_mean (ha.adj.mul ha) (h.left (star A))
  have hl := (Complex.continuous_re.tendsto 0).comp ht
  rw [Complex.zero_re] at hl
  exact hl.congr fun i => (hs_mean_re (A i)).symm

end BoundaryDomains.RankRing
