import Theoretical.Inverse.PhaseBudget.FirstWitness
import Theoretical.Foundations.Tables.Compactness

/-! # Every bounded set of orders is eventually excluded -/

noncomputable section
namespace BoundaryDomains.Phase

open Filter Topology Real Asymptotics
open scoped Classical ENat Matrix Matrix.Norms.L2Operator

variable {V W : Type} [Fintype V] [Fintype W] {E : V → V → Prop} {F : Coeff}
  {q r c C t z u δ : ℝ} {d D a b : ℕ}

theorem small_windows (hδ : 0 < δ) :
    ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z ∧ z ≤ δ := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with z hz hu
  exact ⟨hz,le_of_lt hu⟩

theorem least_order_escape (hs : strict .complex E < q)
    (hδ : 0 < δ) (hw : ∀ z, 0 < z → z ≤ δ → IsGreatest (spectrum F E z) q) :
    Tendsto (leastOrder F E q) (𝓝[>] 0) atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  obtain ⟨w,hw',he⟩ := escape_budget F hs b
  filter_upwards [small_windows hδ,small_windows hw'] with z hz hu
  have hb := he z hu.2
  rw [(least_order_spec (hw z hz.1 hz.2) hz.1.le).1,ENat.natCast_lt_natCast] at hb
  exact hb.le

end BoundaryDomains.Phase
