import Paper.Bounds.Sparse.OrdinaryEdges
import Paper.Bounds.PortEstimates.MatchingOverlap

/-! # Gram lower bounds from incident counts and cut sizes -/

noncomputable section
namespace BoundaryDomains.Bounds

open Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {K : Type} [RCLike K] {k m r : ℕ} {ε b : ℝ}

theorem cluster_from_cuts (hk : 2 ≤ k)
    (T : Fin k → Finset (Fin k × Fin k))
    (ha : ∀ i e, e ∈ T i → e.1 ∈ partners i ∧ e.2 ∈ partners i)
    (hne : ∀ i e, e ∈ T i → e.1 ≠ e.2)
    (hdeg : ∀ i, ∀ x ∈ partners i,
      (((T i).filter fun e => e.1 = x ∨ e.2 = x).card : ℝ) ≤ 20)
    (hcut : ∀ i, ∀ U ⊆ partners i, 2 * U.card ≤ (partners i).card →
      (1/10:ℝ) * U.card ≤ (((T i).filter fun e => ¬ (e.1 ∈ U ↔ e.2 ∈ U)).card : ℝ)) :
    ClusterTests T 4000 20 := by
  refine ⟨hk, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro i e h
    simpa [partners, ne_comm] using ha i e h
  · intro i
    have hc : ((partners i).card:ℝ) = (k:ℝ)-1 := by
      simp [partners, card_erase_of_mem, Nat.cast_sub (show 1 ≤ k by omega)]
    rw [← hc]
    exact count_of_degree (ha i) (hne i) (hdeg i)
  · intro i
    convert scalar_from_cuts (h := 1/10) (D := 20) (by norm_num) (by norm_num)
      (ha i) (hne i) (hdeg i) (hcut i) using 1
    norm_num

/-- Any specified internal graphs satisfying the degree and cut bounds of
III 6.1 give III 6.4, also when the matching is tested with positive error. -/
theorem gram_from_cuts (hk : 2 ≤ k) (hr : 0 < r) (he : 0 ≤ ε)
    (T : Fin k → Finset (Fin k × Fin k))
    (ha : ∀ i e, e ∈ T i → e.1 ∈ partners i ∧ e.2 ∈ partners i)
    (hne : ∀ i e, e ∈ T i → e.1 ≠ e.2)
    (hdeg : ∀ i, ∀ x ∈ partners i,
      (((T i).filter fun e => e.1 = x ∨ e.2 = x).card : ℝ) ≤ 20)
    (hcut : ∀ i, ∀ U ⊆ partners i, 2 * U.card ≤ (partners i).card →
      (1/10:ℝ) * U.card ≤ (((T i).filter fun e => ¬ (e.1 ∈ U ↔ e.2 ∈ U)).card : ℝ))
    (X : Fin k → Fin k → Block K m r)
    (hx : ∀ i j, i ≠ j → (X i j)ᴴ * X i j = 1)
    (hin : ∀ i e, e ∈ T i → ‖(X i e.1)ᴴ * X i e.2 - 1‖ ≤ ε)
    (hout : ∀ i j, i ≠ j → ‖(X i j)ᴴ * X j i‖ ≤ b) :
    (k:ℝ)*r / (1 + (k-1:ℝ) * (24*4000*20*ε + 3*b^2)) ≤ m := by
  have tests := cluster_from_cuts hk T ha hne hdeg hcut
  exact tests.matching_overlap X hr he hx hin hout

end BoundaryDomains.Bounds
