import Theoretical.Semantic.SemanticGraphE3
import Theoretical.Hierarchy.H2.H2RowConcentration

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch BinaryResidue
  BatchAdvice RawParityWitnessVerifierTM LocalArithmetization BinaryIrreducible
  LocalCert AdaptiveSATBlocks

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth
  degreeBound selectedParityFieldWidth slots width adviceTapeCount

noncomputable section

variable {b : Nat}

namespace Family

variable {A : PolynomialSATBatchDecision} {n : Nat} (G : Family A)

open Empirical

def satisfiable (A : PolynomialSATBatchDecision) (z : Index A n) :=
  ∃ y, valid A z y

def covered (bank : G.Bank n b) (z : Index A n) :=
  ∃ i : Fin b, G.covers (readTable bank i) z

def freshHit (bank : G.Bank n b) (a : G.Key n) (z : Index A n) :=
  G.leftOver bank z ∧ G.covers a z

theorem split (bank : G.Bank n b) :
    eventCount _ (satisfiable (n := n) A) =
      eventCount _ (G.covered bank) + eventCount _ (G.leftOver bank) := by
  classical
  simp only [eventCount, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : G.covered bank z
  · obtain ⟨i, ok⟩ := h
    have yes : satisfiable A z := ⟨_, ok⟩
    have hc : G.covered bank z := ⟨i, ok⟩
    have no : ¬ G.leftOver bank z := fun hn => hn.2 hc
    simp [yes, hc, no]
  · have iff : G.leftOver bank z ↔ satisfiable A z :=
      ⟨And.left, fun yes => ⟨yes, h⟩⟩
    simp [h, iff]

theorem score_le (bank : G.Bank n b) (key : Tapes A n → Fin (trials A n) → G.Key n)
    (r : Tapes A n) :
    gains G.covers key r ≤ Empirical.score (G.covered bank) r + gains (G.freshHit bank) key r := by
  classical
  rw [gains, Empirical.score, gains, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [eventCount, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases h : G.covers (key r i) (r i, k)
  · by_cases old : G.covered bank (r i, k)
    · simp [h, old]
    · have add : G.freshHit bank (key r i) (r i, k) := ⟨⟨⟨_, h⟩, old⟩, h⟩
      simp [h, add]
  · simp [h]

/-- A single target on the whole row. For sample i, all other samples
can be used to choose the key. Inside i the program receives both the
query and the complete affine sample. -/
def rowSuccess (n p : Nat) :=
  ∃ key : Tapes A n → Fin (trials A n) → G.Key n,
    OffDiagonal key ∧ Fintype.card (Tapes A n) ≤ p * eventCount _ (fun r =>
      near (satisfiable (n := n) A) (trials A n) (gains G.covers key r))

theorem positions_trials_pos (A : PolynomialSATBatchDecision) (n : Nat) :
    0 < positions A n ∧ 0 < trials A n := by
  have h : 0 < positions A n := by
    have hh : 0 < selectedParityFieldWidth n := by
      rw [selectedParityFieldWidth]
      exact BinarySumCheckField.width_pos _ _
    unfold positions parityRepeats amplificationCopies parityErrorDenominator slots
    positivity
  refine ⟨h, ?_⟩
  unfold trials adviceTapeCount
  positivity

/-- With success at least 1/p on the joint task, one fixed key covers
at least |Ω|/(20p) fresh occurrences on every residual above |Ω|/4. -/
theorem progress {p : Nat} (hit : G.rowSuccess n p) (hp : 2 * p ≤ 2 ^ (n + 2))
    (bank : G.Bank n b)
    (large : Fintype.card (Sample A n) < 4 * eventCount _ (G.leftOver bank)) :
    ∃ a, Fintype.card (Sample A n) ≤ 20 * p * eventCount _ (G.freshHit bank a) := by
  obtain ⟨key, ind, freq⟩ := hit
  obtain ⟨hq, ht⟩ := positions_trials_pos A n
  have rare := (Nat.mul_le_mul_right _ hp).trans (tails n hq (G.covered bank)).1
  refine Empirical.extract ht (G.freshHit bank) ind (20 * p) ?_
  refine aggregate _ _ _ freq rare (fun r win ok => ?_)
  exact fresh _ _ _ (G.split bank) large win ok (G.score_le bank key r)

theorem build_row_bank {p : Nat} (hit : G.rowSuccess n p) (hp : 2 * p ≤ 2 ^ (n + 2))
    (k : Nat) (large : 20 * p * positions A n < k) :
    ∃ bank : G.Bank n k,
      4 * eventCount _ (G.leftOver bank) ≤ Fintype.card (Sample A n) :=
  G.build_budget (20 * p) 4 (fun _ _ bank h => G.progress hit hp bank h) k large

theorem Exact.row {G : Family A} (h : G.Exact) (n : Nat) : G.rowSuccess n 2 := by
  obtain ⟨a, aok⟩ := h n
  let key := fun (_ : Tapes A n) (_ : Fin (trials A n)) => a
  let V := satisfiable (n := n) A
  have eq : G.covers a = V := by
    funext z
    exact propext ⟨fun hz => ⟨_, hz⟩, aok (fun _ => true) z.1 z.2⟩
  refine ⟨key, fun _ _ _ => rfl, ?_⟩
  have subset (r : Tapes A n) (ok : ¬ low V r) :
      near V (trials A n) (gains G.covers key r) := by
    have e : gains G.covers key r = Empirical.score V r := by
      simp only [gains, key, eq, Empirical.score]
    rw [e]
    exact near_of_not_low V r ok
  refine le_trans ?_ (Nat.mul_le_mul_left 2 (eventCount_mono subset))
  have le : 2 ≤ 2 ^ (n + 2) := by
    exact (by decide : 2 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have rare := (Nat.mul_le_mul_right _ le).trans (tails n (positions_trials_pos A n).1 V).2
  have count := eventCount_compl (Ω := Tapes A n) (low V)
  change 2 * eventCount (Tapes A n) (low V) ≤ Fintype.card (Tapes A n) at rare
  have ar (p q c : Nat) (h : p + q = c) (le' : 2 * q ≤ c) : c ≤ 2 * p := by omega
  exact ar _ _ _ count rare

def certifies (key : Tapes A n → Fin (trials A n) → G.Key n) (t : Tag A n) (r : Tapes A n) :=
  ∃ g m, check A n (fun _ => true) (r, t) g
    (m, fun i k => G.propose (fun _ => true) (r i) k (key r i)) = true

private theorem count_event {d : Nat} (m : Transcript d) :
    countBits m = eventCount _ (fun i => m i = true) := by
  classical
  rw [countBits, List.sum_ofFn, eventCount, Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ => by cases m i <;> simp

/-- Every bit counted by the real SAT verifier has a valid generated
assignment, including when the mask and the output are chosen freely. -/
theorem certifies_le {key : Tapes A n → Fin (trials A n) → G.Key n}
    {t : Tag A n} {r : Tapes A n} (ok : G.certifies key t r) :
    t.val ≤ gains G.covers key r := by
  obtain ⟨g, m, pass⟩ := ok
  simp only [check, checkSATCertificates, Bool.and_eq_true, decide_eq_true_eq] at pass
  have validMask := pass.1.1
  rw [List.all_eq_true] at validMask
  simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, id_eq,
    Bool.or_eq_true, Bool.not_eq_true'] at validMask
  refine pass.1.2.trans ?_
  rw [count_event, eventCount_equiv finProdFinEquiv.symm
    (fun p : Fin (trials A n) × Fin (positions A n) => m p.1 p.2 = true), eventCount_pair, gains]
  refine Finset.sum_le_sum fun i _ => eventCount_mono fun k hk => ?_
  rcases validMask (finProdFinEquiv (i, k)) with no | yes
  · simp [hk] at no
  · simpa only [Equiv.symm_apply_apply, covers, valid] using yes

theorem rowSuccess_of_check {p : Nat} {t : Tag A n}
    {key : Tapes A n → Fin (trials A n) → G.Key n} (ind : OffDiagonal key)
    (ht : near (satisfiable (n := n) A) (trials A n) t.val)
    (freq : Fintype.card (Tapes A n) ≤ p * eventCount _ (G.certifies key t)) :
    G.rowSuccess n p := by
  refine ⟨key, ind, freq.trans (Nat.mul_le_mul_left _ (eventCount_mono fun r ok => ?_))⟩
  exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (G.certifies_le ok))) _)

end Family
end
end NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search

namespace NPOracle.H2Closure

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch TodaExistential.Timed
  BinaryResidue BitOracleCount
open PaddedBatch PaddedBatch.Uniform PaddedBatch.Uniform.Search

variable {A : PolynomialSATBatchDecision}

theorem advice_of_row_success (G : Family A) (acc : Accurate A)
    (P : Polynomial Nat) (cut : Nat) (ok : ∀ n, cut ≤ n → G.rowSuccess n (P.eval n)) :
    DeterministicAdvice parityLanguage := by
  obtain ⟨b, big⟩ := SemanticGraph.poly_lt_two_pow (C 2 * P)
  have hn := (Writes.input (id : List Bool → List Bool)).length
  obtain ⟨B, hB⟩ := unary_bound (f := fun n => 20 * P.eval n * positions A n + 1)
    ((((Counts.constant _ 20).mul (hn.eval P)).mul (positions_writer A hn)).add (Counts.constant _ 1))
  apply advice_of_eventual_coverage G acc B (max cut b)
  intro n ge
  have h := big n ((le_max_right _ _).trans ge)
  rw [eval_mul, eval_C] at h
  exact G.build_row_bank (ok n ((le_max_left _ _).trans ge)) (by omega) _ (hB n)

/-- Reaching a single target close to the expected number of satisfiable
slots with inverse-polynomial probability suffices. The targets and keys
may vary with length and the keys may use every other sample in the row. -/
theorem row_success_iff (A : PolynomialSATBatchDecision) (acc : Accurate A) :
    (∃ (G : Family A) (P : Polynomial Nat) (cut : Nat),
      ∀ n, cut ≤ n → G.rowSuccess n (P.eval n)) ↔ DeterministicAdvice parityLanguage := by
  constructor
  · rintro ⟨G, P, cut, ok⟩
    exact advice_of_row_success G acc P cut ok
  · intro h
    obtain ⟨G, ok⟩ := Family.exact_of_advice h A
    exact ⟨G, C 2, 0, fun n _ => by rw [eval_C]; exact ok.row n⟩

end NPOracle.H2Closure
