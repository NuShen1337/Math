import Theoretical.Hierarchy.H2.H2RawCoverage

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch BinaryResidue
  BatchAdvice RawParityWitnessVerifierTM LocalArithmetization BinaryIrreducible
  LocalCert AdaptiveSATBlocks

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth
  degreeBound selectedParityFieldWidth slots width adviceTapeCount

noncomputable section

namespace Decision

open H2Closure

variable {A : PolynomialSATBatchDecision} {n : Nat} (G : Family A)

/-- In decision mode only the first output bit is read. Neither a
satisfying assignment nor a proof of a negative answer is required. -/
def first (A : PolynomialSATBatchDecision) (n : Nat) : Fin (width A (limit n)) :=
  ⟨0, by unfold width; omega⟩

def bits (a : G.Key n) (x : Transcript n) (u : Sample A n) : Transcript (positions A n) :=
  fun k => G.propose x u k a (first A n)

def error (a : G.Key n) (z : Index A n) :=
  bits G a (fun _ => true) z.1 z.2 ≠ answerBit (occurrence A n (fun _ => true) z.1 z.2)

/-- Under the uniform distribution on sample-slot pairs this allows
one error per four samples, counting both false positives and negatives. -/
def accurate (a : G.Key n) :=
  4 * eventCount _ (error G a) ≤ Fintype.card (Sample A n)

def wrong (a : G.Key n) (x : Transcript n) (k : Fin (positions A n)) (u : Sample A n) :=
  bits G a x u k ≠ honest A x u k

theorem transfer (a : G.Key n) (x y : Transcript n) (k : Fin (positions A n)) :
    eventCount _ (wrong G a x k) = eventCount _ (wrong G a y k) := by
  exact Family.slot_law x y k (fun q v =>
    G.generate n a k q v (first A n) ≠ circuitSATBit (paddedCircuit (width A (limit n)) q))

theorem count (a : G.Key n) (x : Transcript n) :
    (∑ k, eventCount _ (wrong G a x k)) = eventCount _ (error G a) := by
  rw [← eventCount_equiv (Equiv.prodComm _ _) (error G a), eventCount_pair]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [transfer G a x (fun _ => true)]
  congr 1
  funext u
  simp only [wrong, honest, padded_circuit_sat_bit _ _ (size A _ _ _ _)]
  rfl

def vote (a : G.Key n) (x : Transcript n) (u : Sample A n) :=
  prediction A n x u (bits G a x u)

theorem vote_bound (acc : Accurate A) {a : G.Key n} (h : accurate G a) (x : Transcript n) :
    3 * eventCount _ (fun u => vote G a x u ≠ wordCircuitParity (List.ofFn x)) ≤
      Fintype.card (Sample A n) := by
  have bd := Family.prediction_bound acc x (bits G a x)
  have le : eventCount _ (fun u => bits G a x u ≠ honest A x u) ≤ eventCount _ (error G a) := by
    refine le_trans (eventCount_mono ?_) ((eventCount_union_fin (wrong G a x)).trans_eq (count G a x))
    intro u diff
    by_contra! same
    exact diff (funext fun k => Classical.byContradiction (same k))
  unfold accurate at h
  unfold vote
  omega

def fails (a : G.Key n) (x : Transcript n) (r : Fin (trials A n) → Sample A n) :=
  trials A n ≤ 2 * repetitionErrors (fun u => vote G a x u ≠ wordCircuitParity (List.ofFn x)) r

theorem simultaneous (acc : Accurate A) {a : G.Key n} (h : accurate G a) :
    ∃ r, ∀ x, ¬ fails G a x r := by
  let R := Fin (trials A n) → Sample A n
  have per (x : Transcript n) : 3 * 2 ^ n * eventCount R (fails G a x) ≤ Fintype.card R :=
    tail A (fun u => vote G a x u ≠ wordCircuitParity (List.ofFn x)) (vote_bound G acc h x) n
  have bd : 3 * eventCount R (fun r => ∃ x, fails G a x r) ≤ Fintype.card R := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 ^ n by positivity)
    rw [← mul_assoc, mul_comm _ 3]
    refine (Nat.mul_le_mul_left _ (eventCount_union_fin (fails G a))).trans ?_
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun x _ => per x).trans_eq (by simp [Transcript, R])
  by_contra! all
  have eq : eventCount R (fun r => ∃ x, fails G a x r) = Fintype.card R := by simp [eventCount, all]
  rw [eq] at bd
  have := Fintype.card_pos (α := R)
  omega

def majority (a : G.Key n) (x : Transcript n) (row : Row A n) :=
  decide (trials A n < 2 * countBits (fun i => vote G a x (row.1 i)))

section Clock

variable {Z : Type} {s : Z → List Bool} {N : Z → Nat}

theorem bits_writer (hn : Counts s N)
    (x : ∀ z, Transcript (N z)) (hx : Writes s (fun z => List.ofFn (x z)))
    (r : ∀ z, Transcript (rowBits A (N z))) (hr : Writes s (fun z => List.ofFn (r z)))
    (a : ∀ z, G.Key (N z)) (ha : Writes s (fun z => List.ofFn (a z)))
    (i : ∀ z, Fin (trials A (N z))) (hi : Counts s (fun z => (i z).val)) :
    Writes s (fun z => List.ofFn (bits G (a z) (x z) ((Decode.row A (N z) (r z)).1 (i z)))) := by
  let q := fun z => positions A (N z)
  apply Writes.digits (positions_writer A hn)
  have gen := G.timed (hn.row q) (fun z => x z.1) (hx.row q)
    (fun z => r z.1) (hr.row q) (fun z => i z.1) (hi.row q) (fun z => z.2)
    (Counts.column s q) (fun z => a z.1) (ha.row q)
  exact Tests.digit gen (fun z => first A (N z.1)) (Counts.constant _ 0)

theorem majority_writer (hn : Counts s N)
    (x : ∀ z, Transcript (N z)) (hx : Writes s (fun z => List.ofFn (x z)))
    (r : ∀ z, Transcript (rowBits A (N z))) (hr : Writes s (fun z => List.ofFn (r z)))
    (a : ∀ z, G.Key (N z)) (ha : Writes s (fun z => List.ofFn (a z))) :
    Tests s (fun z => majority G (a z) (x z) (Decode.row A (N z) (r z))) := by
  let t := fun z => trials A (N z)
  have ht := copies_writer A hn
  have hi := Counts.column s t
  have out := bits_writer G (hn.row t) (fun z => x z.1) (hx.row t)
    (fun z => r z.1) (hr.row t) (fun z => a z.1) (ha.row t) (fun z => z.2) hi
  have v := prediction_writer A (hn.row t) (fun z => x z.1) (hx.row t)
    (fun z => r z.1) (hr.row t) (fun z => z.2) hi _ out
  exact ht.lt ((Counts.constant _ 2).mul (Counts.bits ht
    (fun z i => vote G (a z) (x z) ((Decode.row A (N z) (r z)).1 i)) v))

end Clock

open BitOracleCount H2Lowness

private theorem win (x : Transcript n) (a : G.Key n) (row : Row A n)
    (ok : ¬ fails G a x row.1) :
    majority G a x row = wordCircuitParity (List.ofFn x) := by
  let v := fun i => vote G a x (row.1 i)
  let g := wordCircuitParity (List.ofFn x)
  have eq : repetitionErrors (fun b => b ≠ g) v =
      repetitionErrors (fun u => vote G a x u ≠ g) row.1 := by
    unfold repetitionErrors
    rfl
  exact (count_win v g (fun le => ok (by rw [eq] at le; exact le))).1

/-- An approximate decision algorithm on the reference distribution
suffices to eliminate the oracle on all inputs. -/
theorem advice (acc : Accurate A) (cut : Nat)
    (ok : ∀ n, cut ≤ n → ∃ a : G.Key n, accurate G a) :
    DeterministicAdvice parityLanguage := by
  have hn := (Writes.input (id : List Bool → List Bool)).length
  refine advice_of_replay A G.bits (G.length hn) (fun x row a => majority G a x row)
    (fun h => majority_writer G h) cut ?_
  intro n ge
  obtain ⟨a, ha⟩ := ok n ge
  obtain ⟨tapes, good⟩ := simultaneous G acc ha
  exact ⟨(tapes, 0), a, fun x => win G x a (tapes, 0) (good x)⟩

variable (A) (D : DeterministicAdvice.Bounded CircuitSATGeneratorTM.SAT)

private def trim (m : Nat) (q : List Bool) : BoundedWord m :=
  ⟨q.take m, by simp⟩

def fromSAT : Family A where
  bits n := D.size (width A (limit n))
  length hn := D.clock (width_writer A (limit_writer hn))
  generate n a _ q _ := fun _ => D.run a (trim (width A (limit n)) q)
  timed := by
    intro X s N hn x hx r hr i hi k hk a ha
    have hw := width_writer A (limit_writer hn)
    have hq := occurrence_writer A hn x hx r hr i hi k hk
    let q (z) := occurrence A (N z) (x z) ((Decode.row A _ (r z)).1 (i z)) (k z)
    have test := D.timed hw a (fun z => trim _ (q z)) ha (hq.take hw)
    apply Writes.digits hw
    exact test.row (fun z => width A (limit (N z)))

theorem exact_sat (n : Nat) : ∃ a : (fromSAT A D).Key n, ∀ z, ¬ error (fromSAT A D) a z := by
  obtain ⟨a, ha⟩ := D.correct (width A (limit n))
  refine ⟨a, fun z fail => ?_⟩
  let q := occurrence A n (fun _ => true) z.1 z.2
  have yes := ha (trim (width A (limit n)) q)
  have eq : (trim (width A (limit n)) q).val = q :=
    List.take_of_length_le (size A n (fun _ => true) z.1 z.2)
  rw [eq] at yes
  exact fail yes

end Decision
end
end NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search

namespace NPOracle.H2Closure

open Polynomial BitOracleTime BitEmit RawSATBatch TodaExistential.Timed BitOracleCount
  SATQueryCertificate
open PaddedBatch PaddedBatch.Uniform PaddedBatch.Uniform.Search

/-- Approximate SAT on one explicit distribution upgrades to exact
search on every sample and every input, with no oracle calls at run time. -/
theorem program_of_slot_decision {A : PolynomialSATBatchDecision} (acc : Accurate A)
    (G : Family A) (cut : Nat)
    (ok : ∀ n, cut ≤ n → ∃ a : G.Key n, Decision.accurate G a) :
    ∃ (P : Polynomial Nat) (M : Generator), (Family.ofProgram A P M).Exact :=
  Family.program_of_advice A (Decision.advice G acc cut ok)

/-- The decision problem allows two-sided errors, arbitrary key choices
by length, and the whole affine sample. -/
theorem slot_decision_iff_sat (A : PolynomialSATBatchDecision) (acc : Accurate A) :
    (∃ (G : Family A) (cut : Nat), ∀ n, cut ≤ n → ∃ a : G.Key n, Decision.accurate G a) ↔
      DeterministicAdvice CircuitSATGeneratorTM.SAT := by
  constructor
  · rintro ⟨G, cut, h⟩
    exact (Decision.advice G acc cut h).ph (np_in_ph _ sat_in_np)
  · intro sat
    obtain ⟨D⟩ := sat.bounded
    refine ⟨Decision.fromSAT A D, 0, fun n _ => ?_⟩
    obtain ⟨a, good⟩ := Decision.exact_sat A D n
    exact ⟨a, by simp [Decision.accurate, eventCount, good]⟩

/-- For each accurate batch machine the requested coverage condition
is equivalent to deterministic polynomial advice for the repository's
ordinary circuit SAT language. -/
theorem raw_rate_iff_sat (A : PolynomialSATBatchDecision) (acc : Accurate A) :
    (∃ (P : Polynomial Nat) (M : Generator) (Q : Polynomial Nat) (cut : Nat),
      ∀ n, cut ≤ n → (Family.ofProgram A P M).meanRate n (Q.eval n)) ↔
        DeterministicAdvice CircuitSATGeneratorTM.SAT := by
  constructor
  · intro h
    exact ((raw_rate_iff A acc).mp h).ph (np_in_ph _ sat_in_np)
  · intro h
    obtain ⟨G, cut, ok⟩ := (slot_decision_iff_sat A acc).mpr h
    obtain ⟨P, M, exact'⟩ := program_of_slot_decision acc G cut ok
    refine ⟨P, M, 1, 0, fun n _ => ?_⟩
    rw [eval_one, Family.mean_iff_rate]
    exact exact'.rate n

theorem parity_rate_iff_sat (h : InBPPNPBatch parityLanguage) :
    (∃ A : PolynomialSATBatchDecision, Accurate A ∧
      ∃ (P : Polynomial Nat) (M : Generator) (Q : Polynomial Nat) (cut : Nat),
        ∀ n, cut ≤ n → (Family.ofProgram A P M).meanRate n (Q.eval n)) ↔
        DeterministicAdvice CircuitSATGeneratorTM.SAT := by
  constructor
  · rintro ⟨A, acc, rate⟩
    exact (raw_rate_iff_sat A acc).mp rate
  · intro sat
    obtain ⟨A, acc, _⟩ := parity_advice h
    exact ⟨A, acc, (raw_rate_iff_sat A acc).mpr sat⟩

theorem h2_of_slot_decision (h : InBPPNPBatch parityLanguage)
    {A : PolynomialSATBatchDecision} (acc : Accurate A) (G : Family A) (cut : Nat)
    (ok : ∀ n, cut ≤ n → ∃ a : G.Key n, Decision.accurate G a) : H2Collapse :=
  h2_collapse_npsv h (Decision.advice G acc cut ok).npsv

end NPOracle.H2Closure
