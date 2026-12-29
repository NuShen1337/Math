import Theoretical.Foundations.Quantifiers.PointCostComparison
import Theoretical.Foundations.Coefficients.Density
import Mathlib.Topology.Instances.ENat

/-! # One exclusion window for all coefficient fields -/

noncomputable section
namespace BoundaryDomains

open Filter Topology
open scoped ENat

variable {V : Type*} [Fintype V] {E : V → V → Prop}
variable {τ z w : ℝ} {F H : Coeff} {b d : ℕ}

theorem finite_below_soft (h : τ < soft .complex E) (F : Coeff) (hz : 0 < z) :
    cost F E z τ < ⊤ := by
  have hs : τ < soft F E := by rw [soft_invariant F E]; exact h
  obtain ⟨d,hd⟩ := below_soft hz hs
  exact hd.cost_le.trans_lt (ENat.natCast_lt_top d)

theorem uniform_escape (h : strict .complex E < τ) (b : ℕ) :
    ∃ z : ℝ, 0 < z ∧ ∀ F : Coeff, ∀ w : ℝ, w ≤ z → (b : ℕ∞) < cost F E w τ := by
  obtain ⟨z,hz,he⟩ := escape_budget .complex h b
  exact ⟨z,hz,fun F w hw => (he w hw).trans_le (cost_complex_le F E w τ)⟩

theorem cost_tendsto_top (h : strict .complex E < τ) (F : Coeff) :
    Tendsto (fun z : ℝ => cost F E z τ) (𝓝[>] 0) (𝓝 ⊤) := by
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun b => ?_
  obtain ⟨z,hz,he⟩ := uniform_escape h b
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hz)] with w hw
  exact he F w (le_of_lt hw)

theorem uniform_above_soft (h : soft .complex E < τ) :
    ∃ z : ℝ, 0 < z ∧ ∀ F : Coeff, ∀ w : ℝ, w ≤ z → cost F E w τ = ⊤ := by
  obtain ⟨z,hz,he⟩ := above_soft h
  refine ⟨z,hz,fun F w hw => top_unique ?_⟩
  exact (he w hw).symm.le.trans (cost_complex_le F E w τ)

end BoundaryDomains
