import Statement.Foundations.Quantifiers.EscapeTargets
import Theoretical.Foundations.Quantifiers.PointCostComparison

/-! # The positive-window supremum is the right-hand limit -/

noncomputable section
namespace BoundaryDomains

open Filter Topology
open scoped ENat

variable {V : Type*} [Fintype V] {E : V → V → Prop}
variable {τ z w : ℝ} {F H : Coeff} {b d : ℕ}

theorem tendsto_positive_cost (F : Coeff) (E : V → V → Prop) (τ : ℝ) :
    Tendsto (fun z : ℝ => cost F E z τ) (𝓝[>] 0)
      (𝓝 (⨆ z : ℝ, ⨆ _ : 0 < z, cost F E z τ)) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro x hx
    obtain ⟨z,h⟩ := lt_iSup_iff.mp hx
    obtain ⟨hz,ht⟩ := lt_iSup_iff.mp h
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hz)] with w hw
    exact ht.trans_le (cost_anti F E (le_of_lt hw) le_rfl)
  · intro x hx
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (le_iSup₂ (f := fun z : ℝ => fun _ : 0 < z => cost F E z τ) w hw).trans_lt hx

theorem escape_iff_positive_cost :
    Escapes F E τ ↔ (∀ z : ℝ, 0 < z → cost F E z τ < ⊤) ∧
      (⨆ z : ℝ, ⨆ _ : 0 < z, cost F E z τ) = ⊤ := by
  refine and_congr_right fun _ => ?_
  have hv := tendsto_positive_cost F E τ
  exact ⟨tendsto_nhds_unique hv,fun he => he ▸ hv⟩

theorem Escapes.unbounded (h : Escapes F E τ) (b : ℕ) :
    ∃ z : ℝ, 0 < z ∧ (b : ℕ∞) < cost F E z τ := by
  have hx := (escape_iff_positive_cost.mp h).2
  have ht := (ENat.natCast_lt_top b).trans_eq hx.symm
  obtain ⟨z,hz⟩ := lt_iSup_iff.mp ht
  obtain ⟨hw,hu⟩ := lt_iSup_iff.mp hz
  exact ⟨z,hw,hu⟩

end BoundaryDomains
