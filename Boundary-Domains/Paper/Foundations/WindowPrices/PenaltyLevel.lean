import Theoretical.Foundations.WindowPrices.EdgeCardinal
import Paper.Foundations.Costs.PriceLimit

/-! # The penalty plateau and its strict nonattainment with one charge per edge -/

noncomputable section
namespace BoundaryDomains.Pricing

open Matrix Filter Topology Finset
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {E : V → V → Prop} {d : ℕ}

theorem one_charge_level (he : ∀ x y, G.Adj x y ↔ E x y ∨ E y x)
    (ha : ∀ x y, E x y → ¬ E y x) {b : ℝ} (hs : strict .complex G.Adj = b-1)
    (hw : IsGreatest (spectrum .complex G.Adj (1/2^28)) b)
    (hf : soft .complex G.Adj = b) :
    (∀ d, ∀ P : Table V d, traceError G.Adj P = 2 * traceError E P) ∧
    (∀ l : ℝ, 2^56 ≤ l → beta E l = b) ∧
    (∀ l : ℝ, 2^56 < l → b ∉ rewardedScores E l) := by
  have hE := same_envelope he .complex
  have h₁ : soft .complex E = b := by unfold soft; rw [hE]; exact hf
  have h₂ : envelope .complex E (1/2^28) = soft .complex E := by rw [hE,h₁]; exact hw.csSup_eq
  have h₃ : strict .complex E < soft .complex E := by
    have : strict .complex E = b-1 := by unfold strict; rw [hE]; exact hs
    linarith
  have h₄ : (1:ℝ)/(1/2^28)^2 = 2^56 := by norm_num
  have hz : (0:ℝ) < 1/2^28 := by norm_num
  refine ⟨fun _ => double_edges he ha,fun l hl => ?_,fun l hl => ?_⟩
  · exact (price_plateau hz h₂ (h₄.trans_le hl)).trans h₁
  · rw [← h₁,← price_plateau hz h₂ (h₄.trans_le hl.le)]
    exact price_nonattainment hz h₂ h₃ (h₄.trans_lt hl)

end BoundaryDomains.Pricing
