import Paper.Bounds.NeutralReading.NeutralProfile
import Paper.Bounds.Observation.PositiveStart

/-! # Least observation order after removal of unused coordinates -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Filter Topology Real
open scoped Classical

variable {V : Type} [Fintype V] {E : V → V → Prop} {T x : ℝ}

/-- If an observation is possible, some start on its own span has the
least order among all starts, including those with unused coordinates. -/
theorem least_on_span (ht : 0 ≤ T) (h : (observing E T x).Nonempty) :
    ∃ v : Budget.Trial E, x ≤ v.toRun.reading T ∧
      v.order = leastOrder E T x ∧
      ∀ u : Run E, x ≤ u.reading T → v.order ≤ u.order := by
  obtain ⟨u,hu,hx⟩ := Nat.sInf_mem h
  obtain ⟨v,hv,_,_,he⟩ := Budget.span_run u
  have hx' : x ≤ v.toRun.reading T := hx.trans_eq (he T ht).symm
  have hl : leastOrder E T x ≤ v.order := Nat.sInf_le
    (show v.order ∈ observing E T x from ⟨v.toRun,rfl,hx'⟩)
  have heq : v.order = leastOrder E T x := le_antisymm (hv.trans_eq hu) hl
  refine ⟨v,hx',heq,fun w hw => heq.le.trans ?_⟩
  exact Nat.sInf_le (show w.order ∈ observing E T x from ⟨w,rfl,hw⟩)

variable [Nonempty V] {G : SimpleGraph V} {q : ℕ} {α c C : ℝ}

/-- The constants and the time threshold are unchanged on the initial span. -/
theorem spanning_observation
    (hq : strict .complex G.Adj = q) (ha : 0 < α) (hc : 0 < c)
    (hu : ∀ᶠ η : ℝ in 𝓝[>] 0,
      ∃ d, Minimum .complex G.Adj 0 (strict .complex G.Adj-η) d ∧ (d:ℝ) ≤ C/η)
    (hl : ∀ᶠ z : ℝ in 𝓝[>] 0,
      ∃ d, Minimum .complex G.Adj z q d ∧ c*z^(-α) ≤ log d) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ T : ℝ, 2 * log (log (1/η)) / (α*η) ≤ T →
      ∃ v : Budget.Trial G.Adj, (q:ℝ)-η ≤ v.toRun.reading T ∧
        (∀ u : Run G.Adj, (q:ℝ)-η ≤ u.reading T → v.order ≤ u.order) ∧
        1/(2*η) ≤ (v.order:ℝ) ∧ (v.order:ℝ) ≤ C/η := by
  filter_upwards [neutral_profile_observation hq ha hc hu hl,delay_positive ha]
    with η hh hd T ht
  obtain ⟨hm,hb⟩ := hh T ht
  obtain ⟨v,hv,he,hmin⟩ := least_on_span (hd.trans_le ht).le ⟨_,hm⟩
  exact ⟨v,hv,hmin,by rw [he]; exact hb⟩

end BoundaryDomains.Bounds.Flow
