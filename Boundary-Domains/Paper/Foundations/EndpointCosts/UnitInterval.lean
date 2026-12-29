import Paper.Foundations.EndpointCosts.IntervalClosed
import Paper.Foundations.WindowPrices.PenaltyLevel
import Paper.Foundations.GroupGraphs.SpecifiedUnit

/-! # The upper endpoint and the single-charge penalty on the same joined graph -/

noncomputable section
namespace BoundaryDomains.RootTable

open Program Short Compiler Filter Topology Asymptotics
open scoped Classical ENat

theorem joined_targets (p : Test unitCopies 2 718 → Row (Register 2 718))
    (hp : ∀ i, ∀ {m : ℕ} (X : BoundaryDomains.Table (Register 2 718) m),
      (p i).value X = eval X (mainTests unitCopies 2 i)) :
    let H := undirected _ (global_irrefl p)
    let B := globalQuota p
    let G := graphJoin H (⊥ : SimpleGraph (Fin (B-1)))
    (∀ F, {t | Escapes F G.Adj t} = Set.Ioc ((B:ℝ)-1) (B:ℝ)) ∧
    ∃ E, (∀ x y, G.Adj x y ↔ E x y ∨ E y x) ∧
      (∀ x y, E x y → ¬ E y x) ∧
      (∀ l : ℝ, 2^56 ≤ l → beta E l = B) ∧
      (∀ l : ℝ, 2^56 < l → (B:ℝ) ∉ rewardedScores E l) := by
  let H := undirected _ (global_irrefl p)
  let B := globalQuota p
  let G := graphJoin H (⊥ : SimpleGraph (Fin (B-1)))
  obtain ⟨_,_,_,_,_,_,_,h⟩ := unit_graph_on p hp
  obtain ⟨_,hw,hc,hs⟩ := h .complex
  constructor
  · intro F
    have hl : Reaches .real G.Adj 0 (strict .complex G.Adj) 1 :=
      (reaches_iff one_pos le_rfl).mpr (hc.trans ((h .real).1 _ one_pos).symm).le
    have hplateau (K : Coeff) (z) (hz : 0 < z) (hu : z ≤ 1/2^28) :
        IsGreatest (spectrum K G.Adj z) (soft .complex G.Adj) :=
      hs.symm ▸ (h K).2.1 z hz hu
    have ht := Pricing.plateau_targets (by norm_num) hl hplateau F
    exact ht.trans (congrArg₂ Set.Ioc hc hs)
  obtain ⟨E,he,ha⟩ := Pricing.choose_orientation G
  exact ⟨E,he,ha,(Pricing.one_charge_level he ha hc (hw _ (by norm_num) le_rfl) hs).2⟩

end BoundaryDomains.RootTable
