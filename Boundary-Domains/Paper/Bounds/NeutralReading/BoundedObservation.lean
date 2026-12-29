import Paper.Bounds.NeutralReading.NeutralProfile

/-! # Every fixed order misses the neutral value by a uniform margin -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Finset Filter Topology
open scoped Classical ComplexOrder

open Real
variable {V : Type} [Fintype V] [Nonempty V] {G : SimpleGraph V} {q : ℕ} {α c C : ℝ}

theorem bounded_observation (hq : strict .complex G.Adj = q) (ha : 0 < α) (hc : 0 < c)
    (hu : ∀ᶠ η : ℝ in 𝓝[>] 0,
      ∃ d, Minimum .complex G.Adj 0 (strict .complex G.Adj-η) d ∧ (d:ℝ) ≤ C/η)
    (hl : ∀ᶠ z : ℝ in 𝓝[>] 0,
      ∃ d, Minimum .complex G.Adj z q d ∧ c*z^(-α) ≤ log d) (D : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ T in atTop, ∀ v : Run G.Adj, v.order ≤ D →
      v.reading T < (q:ℝ) - δ := by
  have he : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < 1/(2*((D:ℝ)+1)) :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by positivity))
  obtain ⟨δ,hδ,hh,hd⟩ := ((neutral_profile_observation hq ha hc hu hl).and
    (he.and self_mem_nhdsWithin)).exists
  have hpos : 0 < δ := hd
  have hlt : (D:ℝ) < 1/(2*δ) := by
    rw [lt_div_iff₀ (by positivity)] at hh ⊢
    nlinarith
  refine ⟨δ,hpos,?_⟩
  filter_upwards [eventually_ge_atTop (2 * log (log (1/δ)) / (α*δ))] with T hT v hv
  by_contra! h
  have hm : v.order ∈ observing G.Adj T (q-δ) := ⟨v,rfl,h⟩
  exact hlt.not_ge ((hδ T hT).2.1.trans (Nat.cast_le.mpr ((Nat.sInf_le hm).trans hv)))

end BoundaryDomains.Bounds.Flow
