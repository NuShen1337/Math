import Paper.Bounds.FiniteReadings.AttainedDifference
import Paper.Foundations.GroupGraphs.FullComparison
import Paper.Foundations.GroupGraphs.SpecifiedUnit
import Paper.Bounds.OneTarget.TargetPrice

/-! # Prices and finite-time bounds for the same two graphs of Volume I -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix Program BoundaryDomains.Compiler Capacity Flow Spectral

theorem half_chart (a : RootTable.Test 1 1 718 → Row (RootTable.Register 1 718))
    (ha : ∀ j, ∀ {n : ℕ} (X : Table (RootTable.Register 1 718) n),
      (a j).value X = eval X (RootTable.mainTests 1 1 j)) :
    let H := undirected _ (global_irrefl a)
    let Q := globalQuota a
    (∀ p : ℕ, p.Prime → ∀ F : Coeff,
      endpointBill F H.Adj Q p = {(0,endpointLoss F (1/2) (1/2))}) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      |unadjusted H.Adj T - corrected H.Adj T - 1/2| ≤ C / Real.sqrt T := by
  intro H Q
  obtain ⟨hc,ht,⟨hq,_⟩,⟨hi,_⟩,hx,hr,⟨d,hd,hj⟩⟩ := RootTable.three_values_on a ha
  have hk : 0 < globalQuota a := lt_of_lt_of_le (by decide : 0 < 3) (RootTable.quota_lower a)
  have : Nonempty (GlobalGraph a) :=
    Fintype.card_pos_iff.mp (hc.symm ▸ Nat.mul_pos (by decide : 0 < 11) hk)
  obtain ⟨hs,hw⟩ := ht .complex
  constructor
  · intro p hp F
    rw [at_limit hk hs F hp]
    suffices (globalQuota a:ℝ)-strict F H.Adj = endpointLoss F (1/2) (1/2) by rw [this]
    unfold H
    cases F <;> simp only [endpointLoss,hq,hi,hx,hr] <;> ring
  · have hz : (0:ℝ) < 1/2^27 := by positivity
    have h := attained_difference H hz ((hw _ hz le_rfl).csSup_eq.trans hs.symm)
      hd ((hj d hd (dvd_refl _)).1.trans hx.symm)
    change soft .complex H.Adj = (Q:ℝ) at hs
    change strict .complex H.Adj = (Q:ℝ)-1/2 at hx
    rwa [hs,hx,sub_sub_cancel] at h

theorem unit_chart
    (a : RootTable.Test RootTable.unitCopies 2 718 → Row (RootTable.Register 2 718))
    (ha : ∀ j, ∀ {n : ℕ} (X : Table (RootTable.Register 2 718) n),
      (a j).value X = eval X (RootTable.mainTests RootTable.unitCopies 2 j)) :
    let H := undirected _ (global_irrefl a)
    let B := globalQuota a
    let V := GlobalGraph a ⊕ Fin (B-1)
    let G := graphJoin H (⊥ : SimpleGraph (Fin (B-1)))
    (∀ p : ℕ, p.Prime → ∀ F : Coeff, endpointBill F G.Adj B p = {(0,1)}) ∧
    ∀ T : ℝ, 1 ≤ T →
      1-delta V T ≤ unadjusted G.Adj T - corrected G.Adj T ∧
      unadjusted G.Adj T - corrected G.Adj T ≤ 1+Real.log (1+2^28)/T := by
  intro H B V G
  obtain ⟨_,hB,_,_,_,hc,_,hs⟩ := RootTable.unit_graph_on a ha
  have hk : 0 < B := lt_of_lt_of_le (by decide : 0 < 3) hB
  have : Nonempty (GlobalGraph a ⊕ Fin (B-1)) := hc.nonempty
  obtain ⟨hd,hw,hA,hb⟩ := hs .complex
  constructor
  · intro p hp F
    have he : strict F G.Adj = (B:ℝ)-1 := (hs F).2.2.1
    rw [at_limit hk hb F hp,he,sub_sub_cancel]
  · have hz : (0:ℝ) < 1/2^28 := by positivity
    have h := scalar_difference G hz ((hw _ hz le_rfl).csSup_eq.trans hb.symm)
      ((hd 1 Nat.one_pos).trans hA.symm)
    change soft .complex G.Adj = (B:ℝ) at hb
    change strict .complex G.Adj = (B:ℝ)-1 at hA
    rw [hb,hA,sub_sub_cancel] at h
    simpa only [one_div,inv_inv] using h

end BoundaryDomains.Bounds.Budget
