import Theoretical.Inverse.EffectiveCubic.MatchingSteps
import Theoretical.Inverse.Matching.MatchPort

/-! # Exactly n steps fill the ring except for its distinguished port -/

namespace BoundaryDomains.CodeGraph

open SimpleGraph Cubic Finset
open scoped Classical

variable {n r k : ℕ}

theorem pairsAfter_spec (hn : 0 < n) (hr : 3 ≤ r) (hs : 2*4^(r+1) < n)
    (hl : r ≤ 2*n+1) (hk : k ≤ n) :
    Matching r (pairsAfter r hn k) ∧ (pairsAfter r hn k).card = k := by
  induction k with
  | zero => exact ⟨empty_matching hl,card_empty⟩
  | succ k ih =>
    obtain ⟨he,hc⟩ := ih (by omega)
    obtain ⟨hf,hk'⟩ := nextPairs_spec hn hr hs he (by omega)
    rw [pairsAfter]
    exact ⟨hf,hk'.trans (congrArg Nat.succ hc)⟩

theorem fullPairs_spec (hr : 3 ≤ r) :
    Matching r (fullPairs r) ∧ (fullPairs r).card = portSize r := by
  apply pairsAfter_spec _ hr _ _ le_rfl <;> unfold portSize <;> omega

theorem fullPairs_port (hr : 3 ≤ r) :
    (withPairs (fullPairs r)).Connected ∧
      (r:ℕ∞) ≤ (withPairs (fullPairs r)).egirth ∧
      ∀ x, (withPairs (fullPairs r)).degree x =
        if x = port (portSize r) then 2 else 3 := by
  obtain ⟨h,hc⟩ := fullPairs_spec hr
  exact ⟨(chain_connected _).mono (chain_le _),h.girth,
    fill_degree h (by unfold portSize; omega) hc.ge⟩

end BoundaryDomains.CodeGraph
