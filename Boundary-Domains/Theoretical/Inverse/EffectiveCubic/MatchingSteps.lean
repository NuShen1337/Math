import Theoretical.Inverse.EffectiveCubic.ReplacePair
import Theoretical.Inverse.EffectiveCubic.ShortReach

/-! # One deterministic step finds an admissible pair -/

namespace BoundaryDomains.CodeGraph

open SimpleGraph Cubic Finset
open scoped Classical

variable {n r : ℕ} {M : Pairs n}

theorem first_far (hn : 0 < n) (hs : 2*4^(r+1) < n)
    (h : Matching r M) (u v : Fin n) :
    let i := firstFin hn fun i =>
      left i ∉ shortWalks M (left u) (r+1) ∧ left i ∉ shortWalks M (right v) (r+1)
    left i ∉ near (withPairs M) (left u) (r+1) ∧
    left i ∉ near (withPairs M) (right v) (r+1) := by
  have he := far_point (h.degree_le hn) (left u) (right v) (left_injective n) hs
  have hp : ∃ i, left i ∉ shortWalks M (left u) (r+1) ∧
      left i ∉ shortWalks M (right v) (r+1) := by simpa only [mem_shortWalks] using he
  intro i
  have hh : left i ∉ shortWalks M (left u) (r+1) ∧
      left i ∉ shortWalks M (right v) (r+1) := firstFin_spec hn _ hp
  simpa only [mem_shortWalks] using hh

theorem nextPairs_spec (hn : 0 < n) (hr : 3 ≤ r) (hs : 2*4^(r+1) < n)
    (h : Matching r M) (hc : M.card < n) :
    Matching r (nextPairs r hn M) ∧ (nextPairs r hn M).card = M.card+1 := by
  have hu := first_unused hn Prod.fst hc
  have hv := first_unused hn Prod.snd hc
  obtain ⟨hx,hy⟩ := first_far hn hs h (firstFin hn (· ∉ M.image Prod.fst))
    (firstFin hn (· ∉ M.image Prod.snd))
  exact extendAt_spec hn h hr hu hv hx hy

end BoundaryDomains.CodeGraph
