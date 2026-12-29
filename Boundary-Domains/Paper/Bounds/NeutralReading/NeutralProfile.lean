import Paper.Bounds.FlowLimits.ObservationCost
import Paper.Bounds.Spectra.FixedMass
import Statement.Inverse.Construction.Definitions

/-! # The observation law for every graph with the two neutral order estimates -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open scoped Classical

open Filter Topology Real

variable {V : Type} [Fintype V] [Nonempty V] {G : SimpleGraph V}
  {q : ℕ} {α c C : ℝ}

theorem neutral_profile_observation
    (hq : strict .complex G.Adj = q) (ha : 0 < α) (hc : 0 < c)
    (hu : ∀ᶠ η : ℝ in 𝓝[>] 0,
      ∃ d, Minimum .complex G.Adj 0 (strict .complex G.Adj-η) d ∧ (d:ℝ) ≤ C/η)
    (hl : ∀ᶠ z : ℝ in 𝓝[>] 0,
      ∃ d, Minimum .complex G.Adj z q d ∧ c*z^(-α) ≤ log d) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ T : ℝ, 2 * log (log (1/η)) / (α*η) ≤ T →
      leastOrder G.Adj T (q-η) ∈ observing G.Adj T (q-η) ∧
      1/(2*η) ≤ (leastOrder G.Adj T (q-η):ℝ) ∧
        (leastOrder G.Adj T (q-η):ℝ) ≤ C/η := by
  have hpos : 0 < q := Nat.cast_pos (α := ℝ) |>.mp
    ((Spectral.strict_pos .complex (E := G.Adj) (fun v => G.loopless.irrefl v)).trans_eq hq)
  refine observation_cost hpos ha hc ?_ ?_
  · rw [hq] at hu
    filter_upwards [hu] with η hη
    obtain ⟨d,hm,hd⟩ := hη
    exact ⟨d,hm.hit,hd⟩
  filter_upwards [hl,self_mem_nhdsWithin] with z hz hz' m hm
  obtain ⟨d,hd,h⟩ := hz
  have hz0 : 0 ≤ z := le_of_lt hz'
  rw [one_div,Real.inv_rpow hz0,← Real.rpow_neg hz0]
  exact h.trans (log_le_log (Nat.cast_pos.mpr hd.hit.1) (by exact_mod_cast hd.lower m hm))

end BoundaryDomains.Bounds.Flow
