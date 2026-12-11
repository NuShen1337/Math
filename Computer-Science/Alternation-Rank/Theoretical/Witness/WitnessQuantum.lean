import Theoretical.Witness.AdaptiveCoupling
import Theoretical.Quantum.Measurement

open scoped BigOperators

namespace NPOracle

/-- Uniform average disturbance of a batch conditional on the entire actual
oracle, with any address encoding and workspace independent of the unseen witnesses. -/
theorem observed_witness_batch_dist {labels marks k : Nat} {S Addr Work : Type}
    [Fintype (BatchBasis Addr Work k)]
    {le : S → S → Prop} (hrefl : ∀ F, le F F)
    {active : S → Fin labels → Prop}
    (hm : ∀ {F H}, le F H → ∀ i, active F i → active H i)
    (F : S) (z₀ : Witnesses labels marks) (hmarks : 0 < marks)
    (question : Addr → WitnessQuestion labels marks) (budget : Nat)
    (hbudget : ∀ a, (question a).cost ≤ budget)
    (x : EuclideanSpace ℂ (BatchBasis Addr Work k)) (hx : ‖x‖ = 1) :
    let Ω := ObservedWitnesses (active F) z₀
    let original := fun a => (question a).answer (active F) z₀
    let simulate := fun (z : Ω) a => (question a).monotoneAnswer le active F z.val
    ∑ z, uniformPrior Ω z * dist (basisPermutation (batchPermutation original) x)
        (basisPermutation (batchPermutation (simulate z)) x)
      ≤ 2 * Real.sqrt (k * (budget : ℝ) / marks) := by
  classical
  dsimp only
  let Ω := ObservedWitnesses (active F) z₀
  let original := fun a => (question a).answer (active F) z₀
  let simulate := fun (z : Ω) a => (question a).monotoneAnswer le active F z.val
  have : Nonempty Ω := ⟨⟨z₀, fun _ _ => rfl⟩⟩
  have hc : 0 < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hd : 0 < (marks : ℝ) := Nat.cast_pos.mpr hmarks
  have haddr (a : Addr) : ∑ z, uniformPrior Ω z * (if original a ≠ simulate z a then 1 else 0)
      ≤ (budget : ℝ) / marks := by
    let P (z : Ω) := original a ≠ simulate z a
    have he : (∑ z, uniformPrior Ω z * (if original a ≠ simulate z a then 1 else 0)) =
        (eventCount Ω P : ℝ) / (Fintype.card Ω : ℝ) := by
      rw [← uniformPrior_event P]
      apply Finset.sum_congr rfl
      intro z _
      by_cases h : P z
      · have ha : original a ≠ simulate z a := h
        simp [ha, h]
      · have ha : ¬ original a ≠ simulate z a := h
        simp [ha, h]
    rw [he, div_le_div_iff₀ hc hd]
    have h := witness_question_conditional_error (le := le) (active := active)
      hrefl hm F z₀ (question a)
    have hab : marks * eventCount Ω P ≤ budget * Fintype.card Ω :=
      h.trans (Nat.mul_le_mul_right _ (hbudget a))
    rw [mul_comm (eventCount Ω P : ℝ)]
    exact_mod_cast hab
  have h := coherent_batch_bound (uniformPrior Ω) uniformPrior_nonneg
    (uniformPrior_total Ω) original simulate x hx ((budget : ℝ) / marks) haddr
  simpa only [mul_div_assoc] using h

end NPOracle
