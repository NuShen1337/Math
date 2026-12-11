import Theoretical.Witness.AdaptiveCoupling
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace NPOracle

variable {labels marks : Nat} {S Outcome : Type}
variable {le : S → S → Prop} {active : S → Fin labels → Prop}

theorem hidden_witness_mean_mismatch (hrefl : ∀ F, le F F)
    (hm : ∀ {F H}, le F H → ∀ i, active F i → active H i) (F : S) (hmarks : 0 < marks)
    (tree : OracleDecision (WitnessQuestion labels marks) Outcome) (budget : Nat)
    (hbudget : ∀ z, ((tree.trace (fun q => q.answer (active F) z)).map WitnessQuestion.cost).sum ≤ budget) :
    let Ω := Witnesses labels marks
    let original := fun (z : Ω) => tree.eval (fun q => q.answer (active F) z)
    let simulate := fun (z : Ω) => tree.eval (fun q => q.monotoneAnswer le active F z)
    (∑ z, uniformPrior Ω z * (@ite ℝ (original z ≠ simulate z) (Classical.propDecidable _) 1 0)) ≤
      (budget : ℝ) / marks := by
  classical
  dsimp only
  apply lift_observed_average (active F) hmarks
  intro z₀
  let Ω := ObservedWitnesses (active F) z₀
  let actual (z : Witnesses labels marks) := tree.eval (fun q => q.answer (active F) z)
  let simulate (z : Witnesses labels marks) := tree.eval (fun q => q.monotoneAnswer le active F z)
  let P (z : Ω) := actual z₀ ≠ simulate z.val
  have actual_eq (z : Ω) : actual z.val = actual z₀ := by
    unfold actual
    congr 1
    funext q
    exact q.answer_eq_of_observation z.property
  have hs : (∑ z : Ω, uniformPrior Ω z *
      (@ite ℝ (actual z.val ≠ simulate z.val) (Classical.propDecidable _) 1 0)) =
      ∑ z : Ω, uniformPrior Ω z * (@ite ℝ (P z) (Classical.propDecidable _) 1 0) := by
    apply Finset.sum_congr rfl
    intro z _
    have eqMismatch : (actual z.val ≠ simulate z.val) ↔ P z := by simp [P, actual_eq]
    by_cases h : P z
    · rw [ite_eq_left (eqMismatch.mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt eqMismatch.mp h), ite_eq_right h]
  change (∑ z : Ω, uniformPrior Ω z *
    (@ite ℝ (actual z.val ≠ simulate z.val) (Classical.propDecidable _) 1 0)) ≤ _
  rw [hs, uniformPrior_event]
  have : Nonempty Ω := ⟨⟨z₀, fun _ _ => rfl⟩⟩
  have hc : 0 < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hd : 0 < (marks : ℝ) := Nat.cast_pos.mpr hmarks
  rw [div_le_div_iff₀ hc hd, mul_comm (eventCount Ω P : ℝ)]
  have h := classical_hidden_witness_coupling (le := le) (active := active) hrefl hm F z₀ tree
  have h' : marks * eventCount Ω P ≤ budget * Fintype.card Ω :=
    h.trans (Nat.mul_le_mul_right _ (hbudget z₀))
  exact_mod_cast h'

/-- M5 with independent external random tapes, arbitrary output events, and
the full uniform witness distribution. -/
theorem randomized_classical_witness_event {Tape : Type} [Fintype Tape]
    (prior : Tape → ℝ) (prior_nonneg : ∀ t, 0 ≤ prior t) (prior_total : ∑ t, prior t = 1)
    (hrefl : ∀ F, le F F) (hm : ∀ {F H}, le F H → ∀ i, active F i → active H i)
    (F : S) (hmarks : 0 < marks) (tree : Tape → OracleDecision (WitnessQuestion labels marks) Outcome)
    (event : Outcome → Prop) (budget : Nat)
    (hbudget : ∀ t z,
      (((tree t).trace (fun q => q.answer (active F) z)).map WitnessQuestion.cost).sum ≤ budget) :
    let Ω := Witnesses labels marks
    let actual t (z : Ω) := (tree t).eval (fun q => q.answer (active F) z)
    let simulate t (z : Ω) := (tree t).eval (fun q => q.monotoneAnswer le active F z)
    let measure (run : Tape → Ω → Outcome) :=
      ∑ t, prior t * ∑ z, uniformPrior Ω z *
        (@ite ℝ (event (run t z)) (Classical.propDecidable _) 1 0)
    |measure actual - measure simulate| ≤ min 1 ((budget : ℝ) / marks) := by
  classical
  dsimp only
  let Ω := Witnesses labels marks
  let actual t (z : Ω) := (tree t).eval (fun q => q.answer (active F) z)
  let simulate t (z : Ω) := (tree t).eval (fun q => q.monotoneAnswer le active F z)
  let V (x : Outcome) : ℝ := if event x then 1 else 0
  let E (run : Tape → Ω → Outcome) (t : Tape) := ∑ z, uniformPrior Ω z * V (run t z)
  let measure (run : Tape → Ω → Outcome) := ∑ t, prior t * E run t
  have : Nonempty Ω := ⟨fun _ => ⟨0, hmarks⟩⟩
  have hV₀ (x : Outcome) : 0 ≤ V x := by by_cases h : event x <;> simp [V, h]
  have hV₁ (x : Outcome) : V x ≤ 1 := by by_cases h : event x <;> simp [V, h]
  have hE₀ (run : Tape → Ω → Outcome) (t : Tape) : 0 ≤ E run t :=
    Finset.sum_nonneg (fun z _ => mul_nonneg (uniformPrior_nonneg z) (hV₀ _))
  have hE₁ (run : Tape → Ω → Outcome) (t : Tape) : E run t ≤ 1 := by
    calc
      _ ≤ ∑ z, uniformPrior Ω z * 1 := Finset.sum_le_sum
        (fun z _ => mul_le_mul_of_nonneg_left (hV₁ _) (uniformPrior_nonneg _))
      _ = 1 := by simp [uniformPrior_total Ω]
  have h₀ (run : Tape → Ω → Outcome) : 0 ≤ measure run :=
    Finset.sum_nonneg (fun t _ => mul_nonneg (prior_nonneg t) (hE₀ _ _))
  have h₁ (run : Tape → Ω → Outcome) : measure run ≤ 1 := by
    calc
      _ ≤ ∑ t, prior t * 1 := Finset.sum_le_sum
        (fun t _ => mul_le_mul_of_nonneg_left (hE₁ _ _) (prior_nonneg t))
      _ = 1 := by simpa using prior_total
  have ht (t : Tape) : |E actual t - E simulate t| ≤ (budget : ℝ) / marks := by
    unfold E
    rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (hidden_witness_mean_mismatch (le := le) (active := active) hrefl hm F hmarks
      (tree t) budget (hbudget t))
    apply Finset.sum_le_sum
    intro z _
    rw [← mul_sub, abs_mul, abs_of_nonneg (uniformPrior_nonneg z)]
    apply mul_le_mul_of_nonneg_left _ (uniformPrior_nonneg z)
    change |V (actual t z) - V (simulate t z)| ≤
      @ite ℝ (actual t z ≠ simulate t z) (Classical.propDecidable _) 1 0
    by_cases he : actual t z = simulate t z
    · rw [ite_eq_right (not_not_intro he), he, sub_self, abs_zero]
    · rw [ite_eq_left he, abs_le]
      exact ⟨by linarith [hV₀ (actual t z), hV₁ (simulate t z)],
        by linarith [hV₁ (actual t z), hV₀ (simulate t z)]⟩
  change |measure actual - measure simulate| ≤ _
  apply le_min
  · rw [abs_le]
    exact ⟨by linarith [h₀ actual, h₁ simulate], by linarith [h₁ actual, h₀ simulate]⟩
  · unfold measure
    rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ t, prior t * ((budget : ℝ) / marks) := by
        apply Finset.sum_le_sum
        intro t _
        rw [← mul_sub, abs_mul, abs_of_nonneg (prior_nonneg t)]
        exact mul_le_mul_of_nonneg_left (ht t) (prior_nonneg t)
      _ = _ := by rw [← Finset.sum_mul, prior_total, one_mul]

end NPOracle
