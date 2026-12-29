import Paper.Bounds.FlowLimits.GapExample
import Theoretical.Bounds.Observation.MotionBounds

/-! # The long-time average converges to the same trajectory limit -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d m n : ℕ} {M N Z : Square d}
variable {V : Type} [Fintype V] {P : Table V d} {Q : ℝ → Table V d}
variable {X Y : ℝ → Square d} {t T : ℝ}

open Filter Topology intervalIntegral

theorem mean_tail (hq : IsPath P Q) (hp : ∀ t ≥ 0, ∀ i, IsProjection (Q t i))
    (ht : 0 ≤ t) (htT : t ≤ T) (hT : 0 < T) :
    average P Q T ≤ value P (Q t) +
      ((∫ s in (0:ℝ)..t, value P (Q s)) - t*value P (Q t))/T := by
  have hc : ContinuousOn (fun s => value P (Q s)) (Set.Icc (0:ℝ) T) := fun s hs =>
    (dissipates hq hs.1 (hp s hs.1)).continuousAt.continuousWithinAt
  have h₁ := (hc.mono (Set.Icc_subset_Icc_right htT)).intervalIntegrable_of_Icc
    (μ:=MeasureTheory.volume) ht
  have h₂ := (hc.mono (Set.Icc_subset_Icc_left ht)).intervalIntegrable_of_Icc
    (μ:=MeasureTheory.volume) htT
  have he := intervalIntegral.integral_mono_on htT h₂
    (intervalIntegrable_const (c:=value P (Q t))) (fun s hs =>
      value_antitone hq hp ht (ht.trans hs.1) hs.1)
  rw [integral_const,smul_eq_mul] at he
  rw [average,← integral_add_adjacent_intervals h₁ h₂,inv_mul_le_iff₀ hT,
    mul_add,mul_div_cancel₀ _ hT.ne']
  linarith

theorem Run.mean_converges {E : V → V → Prop} (v : Run E) :
    ∃ a : ℝ, Tendsto v.reading atTop (𝓝 a) ∧
      Tendsto (average v.initial v.path) atTop (𝓝 a) := by
  obtain ⟨a,h⟩ := v.converges
  refine ⟨a,h,tendsto_order.mpr ⟨fun b hb => ?_,fun b hb => ?_⟩⟩
  · filter_upwards [h.eventually (lt_mem_nhds hb),eventually_gt_atTop (0:ℝ)] with t ht ht'
    exact ht.trans_le (last_le_mean v.solves v.proj ht')
  obtain ⟨t,ht,he⟩ := ((eventually_ge_atTop (0:ℝ)).and (h.eventually (gt_mem_nhds hb))).exists
  let C := (∫ s in (0:ℝ)..t, value v.initial (v.path s)) - t*value v.initial (v.path t)
  have hf : Tendsto (fun T : ℝ => v.reading t + C/T) atTop (𝓝 (v.reading t)) := by
    simpa using (tendsto_const_nhds (x:=v.reading t)).add (tendsto_const_nhds.div_atTop
      (tendsto_id (α:=ℝ)) (a:=C))
  filter_upwards [hf.eventually (gt_mem_nhds he),eventually_ge_atTop t,
    eventually_gt_atTop (0:ℝ)] with T h1 h2 h3
  exact (mean_tail v.solves v.proj ht h2 h3).trans_lt h1

end BoundaryDomains.Bounds.Flow
