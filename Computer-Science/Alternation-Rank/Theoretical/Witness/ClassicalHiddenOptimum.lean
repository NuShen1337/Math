import Theoretical.Witness.ClassicalHiddenOptimumModel
import Theoretical.Witness.ClassicalWitnessSearch
import Theoretical.Witness.WitnessBatches

open scoped BigOperators

namespace NPOracle.WitnessBatchPlan

open OrderedWitness

variable {a marks r m : Nat}

private theorem implement_ordered_word (w : Fin (a + 1) → Bool)
    (h : wordChanges w + 1 ≤ balancedCapacity r m) :
    ∃ P : MonotoneBatchPlan (Fin (a + 1)) (· ≤ ·) r m, ∀ i, P.eval i = w i := by
  let e := extendWord w
  let rank (i : Fin (a + 1)) := prefixChanges e i.val
  have hr (i j : Fin (a + 1)) (hij : i ≤ j) : rank i ≤ rank j := prefixChanges_mono e hij
  have hbound (i : Fin (a + 1)) : rank i ≤ wordChanges w := by
    rw [← prefixChanges_wordChanges]
    exact prefixChanges_mono e (Nat.le_of_lt_succ i.isLt)
  obtain ⟨P, hP⟩ := bounded_rank_search rank hr (fun k => Bool.xor (e 0) (k % 2 == 1))
    (wordChanges w) r m hbound h
  refine ⟨P, fun i => ?_⟩
  rw [hP]
  change Bool.xor (e 0) (prefixChanges e i.val % 2 == 1) = w i
  rw [← output_from_prefixChanges]
  simp [e, extendWord, i.isLt]

private theorem lift_attaining_words {K draws wins : Nat}
    (hw : ExactWordSuccess a K draws wins) (hcap : K + 1 ≤ balancedCapacity r m) :
    ∃ plans : Fin draws → WitnessBatchPlan a marks r m,
      (∀ (i : Fin (a + 1)) (z : Witnesses a marks),
        (∑ d, uniformPrior _ d * correctness OrderedWitness.active (plans d) z i) =
          (wins : ℝ) / draws) ∧
      ∀ d answer, (((plans d).tree.trace answer).map WitnessQuestion.cost).sum ≤ m := by
  classical
  obtain ⟨⟨words, hword, hpositions⟩, _⟩ := hw
  choose P hP using fun d => implement_ordered_word (words d) ((Nat.succ_le_succ (hword d)).trans hcap)
  choose Q hQ hcost using fun d => classical_search_realization (marks := marks) (P d)
  refine ⟨Q, fun i z => ?_, hcost⟩
  simp only [correctness, hQ, hP, uniformPrior, Fintype.card_fin]
  rw [← Finset.mul_sum, ← Nat.cast_sum, ← total_eq_sum]
  change (draws : ℝ)⁻¹ * (positionCorrect words i : ℝ) = _
  rw [hpositions i, div_eq_mul_inv, mul_comm]

/-- The exact abstract randomized minimax probability is achieved by
the genuinely implemented threshold witness queries for every fixed hidden mark tuple. -/
theorem classical_hidden_randomized_attains (a marks r m : Nat) :
    let K := min a (balancedCapacity r m - 1)
    ∃ draws : Nat, 0 < draws ∧ ∃ plans : Fin draws → WitnessBatchPlan a marks r m,
      (∀ (i : Fin (a + 1)) (z : Witnesses a marks),
        (∑ d, uniformPrior _ d * correctness OrderedWitness.active (plans d) z i) = minimax a K) ∧
      ∀ d answer, (((plans d).tree.trace answer).map WitnessQuestion.cost).sum ≤ m := by
  let K := min a (balancedCapacity r m - 1)
  have hcap : K + 1 ≤ balancedCapacity r m := by
    have h0 := balancedCapacity_pos r m
    have hK : K ≤ balancedCapacity r m - 1 := min_le_right ..
    omega
  by_cases hzero : a = 0
  · subst a
    obtain ⟨plans, hcorrect, hcost⟩ := lift_attaining_words (marks := marks) (exact_randomized_zero K) hcap
    exact ⟨1, by decide, plans, fun i z => by simpa [minimax] using hcorrect i z, hcost⟩
  have ha : 0 < a := Nat.pos_of_ne_zero hzero
  have h := exact_randomized_words a K ha (min_le_left _ _)
  by_cases hpar : (a - K) % 2 = 0
  · rw [ite_eq_left hpar] at h
    obtain ⟨plans, hcorrect, hcost⟩ := lift_attaining_words (marks := marks) h hcap
    refine ⟨a, ha, plans, fun i z => ?_, hcost⟩
    change _ = minimax a K
    simpa [minimax, hzero, hpar] using hcorrect i z
  · rw [ite_eq_right hpar] at h
    obtain ⟨plans, hcorrect, hcost⟩ := lift_attaining_words (marks := marks) h hcap
    refine ⟨a + 1, by positivity, plans, fun i z => ?_, hcost⟩
    change _ = minimax a K
    simpa [minimax, hzero, hpar] using hcorrect i z

private theorem weighted_classical_upper {a marks r m budget : Nat} {p : ℝ} (hmarks : 0 < marks)
    (h : ClassicalHiddenAchieves a marks r m budget p) :
    let K := min a (balancedCapacity r m - 1)
    let δ := min 1 ((a : ℝ) * budget / marks)
    p ≤ (1 - δ) * minimax a K + δ := by
  obtain ⟨Tape, finite, prior, plans, hp, hn, hbudget, hsuccess⟩ := h
  let _ : Fintype Tape := finite
  exact hidden_batch_minimax prior hp hn hmarks OrderedWitness.active
    (fun {i j} h e he => lt_of_lt_of_le he h) (fun e => e.isLt) plans budget hbudget p hsuccess

/-- Q3b together with the realizable randomized strategy bounds the
hidden-witness optimum on both sides in the same finite model. -/
theorem classical_hidden_optimum_compare {a marks r m budget : Nat}
    (hmarks : 0 < marks) (hbudget : m ≤ budget) :
    let K := min a (balancedCapacity r m - 1)
    let δ := min 1 ((a : ℝ) * budget / marks)
    minimax a K ≤ classicalHiddenOptimum a marks r m budget ∧
      classicalHiddenOptimum a marks r m budget ≤ (1 - δ) * minimax a K + δ := by
  let K := min a (balancedCapacity r m - 1)
  let δ := min 1 ((a : ℝ) * budget / marks)
  let _ : Nonempty (Witnesses a marks) := ⟨fun _ => ⟨0, hmarks⟩⟩
  obtain ⟨draws, hdraws, plans, hsuccess, hcost⟩ := classical_hidden_randomized_attains a marks r m
  let _ : Nonempty (Fin draws) := ⟨⟨0, hdraws⟩⟩
  have hfit : ClassicalHiddenAchieves a marks r m budget (minimax a K) := by
    refine ⟨Fin draws, inferInstance, uniformPrior _, plans, uniformPrior_nonneg, uniformPrior_total _,
      fun i d z => (hcost d _).trans hbudget, fun i => le_of_eq ?_⟩
    symm
    calc
      _ = ∑ d, ∑ z, uniformPrior _ z * (uniformPrior _ d * correctness OrderedWitness.active (plans d) z i) := by
        apply Finset.sum_congr rfl
        intro d _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _
        ring
      _ = ∑ z, uniformPrior _ z * ∑ d, uniformPrior _ d * correctness OrderedWitness.active (plans d) z i := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ = _ := by simp only [hsuccess, ← Finset.sum_mul, uniformPrior_total, one_mul, K]
  have hbdd : BddAbove {p | ClassicalHiddenAchieves a marks r m budget p} :=
    ⟨(1 - δ) * minimax a K + δ, fun _ h => weighted_classical_upper hmarks h⟩
  exact ⟨le_csSup hbdd hfit, csSup_le ⟨_, hfit⟩ (fun _ h => weighted_classical_upper hmarks h)⟩

end NPOracle.WitnessBatchPlan
