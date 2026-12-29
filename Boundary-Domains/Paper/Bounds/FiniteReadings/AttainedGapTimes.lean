import Paper.Bounds.FiniteReadings.AttainedDifference
import Paper.Foundations.GroupGraphs.FullComparison

/-! # A square-root difference rate on the three-domain example -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Matrix Flow Spectral
open scoped Classical

theorem half_gap_times :
    ∃ (p : RootTable.Test 1 1 718 → Compiler.Row (RootTable.Register 1 718))
      (H : SimpleGraph (Compiler.GlobalGraph p)) (C : ℝ),
      Fintype.card (Compiler.GlobalGraph p) = 11*Compiler.globalQuota p ∧
      soft .complex H.Adj = (Compiler.globalQuota p:ℝ) ∧
      strict .complex H.Adj = (Compiler.globalQuota p:ℝ)-1/2 ∧
      0 < C ∧ ∀ T : ℝ, 1 ≤ T →
        |unadjusted H.Adj T - corrected H.Adj T - 1/2| ≤ C / Real.sqrt T := by
  obtain ⟨p,H,hc,ht,⟨hq,_⟩,_,hx,_,⟨d,hd,hj⟩⟩ := RootTable.three_values
  let Q := Compiler.globalQuota p
  let V := Compiler.GlobalGraph p
  have h0 : (0:ℝ) ≤ strict .rational H.Adj :=
    (score_nonneg _).trans ((fits_zero .rational H.Adj 1 le_rfl).le_envelope Nat.one_pos)
  have hk : 0 < Q := by
    have hj : (0:ℝ) < Q := by unfold Q; linarith
    exact_mod_cast hj
  have : Nonempty V :=
    Fintype.card_pos_iff.mp (hc.symm ▸ Nat.mul_pos (by decide : 0 < 11) hk)
  obtain ⟨ha,hw⟩ := ht .complex
  have hz : (0:ℝ) < 1/2^27 := by positivity
  obtain ⟨C,hC,h⟩ := attained_difference H hz ((hw _ hz le_rfl).csSup_eq.trans ha.symm)
    hd ((hj d hd (dvd_refl _)).1.trans hx.symm)
  rw [ha,hx,sub_sub_cancel] at h
  exact ⟨p,H,C,hc,ha,hx,hC,h⟩

end BoundaryDomains.Bounds.Budget
