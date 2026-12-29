import Paper.Inverse.PhaseBudget.WitnessInterval
import Theoretical.Inverse.PhaseBudget.LeastOrderRate
import Paper.Foundations.Packing.JoinUnit

/-! # The cost law and the uniform budget inverse from complex witnesses -/

noncomputable section
namespace BoundaryDomains.Phase

open Filter Topology Real Asymptotics
open scoped Classical ENat Matrix Matrix.Norms.L2Operator

variable {V W : Type} [Fintype V] [Fintype W] {E : V → V → Prop} {F : Coeff}
  {q r c C t z u δ : ℝ} {d D a b : ℕ}

theorem common_order_bound (hC : 0 < C)
    (hh : ∀ᶠ z : ℝ in 𝓝[>] 0,
      ∃ d : ℕ, 0 < d ∧ log (d:ℝ) ≤ C * rate z ∧ Reaches .complex E z q (11*d)) :
    ∀ᶠ z : ℝ in 𝓝[>] 0,
      ∃ d : ℕ, log (d:ℝ) ≤ (log 22+8*C) * rate z ∧ ∀ F, Reaches F E z q d := by
  filter_upwards [half_tends.eventually hh,time_tends.eventually (eventually_gt_atTop 1),
    self_mem_nhdsWithin] with z h hu hz
  change 0 < z at hz
  obtain ⟨d,hd,hl,he⟩ := h
  exact ⟨_,physical_log hz hu hC hd hl,
    (he.realify.rational_of_real (by linarith : z/2 < z)).enlarge_rational⟩

theorem phase_window (hs : strict .complex E < q) (hδ : 0 < δ)
    (hw : ∀ F z, 0 < z → z ≤ δ → IsGreatest (spectrum F E z) q)
    (hC : 0 < C)
    (hh : ∀ᶠ z : ℝ in 𝓝[>] 0,
      ∃ d : ℕ, 0 < d ∧ log (d:ℝ) ≤ C * rate z ∧ Reaches .complex E z q (11*d)) :
    PhaseBudget E q δ := by
  have hb := common_order_bound hC hh
  have hk : 0 < log 22+8*C := add_pos (log_pos (by norm_num)) (by positivity)
  obtain ⟨c,hc,hu⟩ := inverse_coefficient hk
  refine ⟨fun F => ⟨fun z hz ht => least_order_spec (hw F z hz ht) hz.le,
    least_order_escape hs hδ (hw F),minimum_rate hδ hk (hw F) ?_⟩,c,hc,
    fun u h₁ h₂ => witness_interval hδ hw hb h₁ (hu u h₁ h₂)⟩
  filter_upwards [hb] with z h
  obtain ⟨d,hl,he⟩ := h
  exact ⟨d,hl,he F⟩

end BoundaryDomains.Phase
