import Paper.Bounds.FiniteReadings.AttainedDifference
import Paper.Foundations.GroupGraphs.UnitExample

/-! # Explicit finite-time difference bounds on the unit-gap graph -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Matrix Flow Spectral
open scoped Classical

theorem unit_gap_times :
    ∃ (B : ℕ) (Y : Type) (_ : Fintype Y) (G : SimpleGraph Y),
      3 ≤ B ∧ G.Connected ∧ Fintype.card Y = 12*B-1 ∧
      (∀ d, 0 < d → optimum .complex G.Adj d 0 = (B:ℝ)-1) ∧
      soft .complex G.Adj = (B:ℝ) ∧
      ∀ T : ℝ, 1 ≤ T →
        1-delta Y T ≤ unadjusted G.Adj T - corrected G.Adj T ∧
        unadjusted G.Adj T - corrected G.Adj T ≤ 1+Real.log (1+2^28)/T := by
  obtain ⟨B,Y,hY,G,hb,hc,hn,h⟩ := RootTable.unit_example
  let : Nonempty Y := hc.nonempty
  obtain ⟨hd,hw,hA,ha,_,_⟩ := h .complex
  have hz : (0:ℝ) < 1/2^28 := by positivity
  have hs := scalar_difference G hz ((hw _ hz le_rfl).csSup_eq.trans ha.symm)
    ((hd 1 Nat.one_pos).trans hA.symm)
  rw [ha,hA,sub_sub_cancel] at hs
  refine ⟨B,Y,hY,G,hb,hc,hn,hd,ha,?_⟩
  simpa only [one_div,inv_inv] using hs

end BoundaryDomains.Bounds.Budget
