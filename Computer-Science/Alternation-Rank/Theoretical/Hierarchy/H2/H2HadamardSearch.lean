import Theoretical.Hierarchy.H2.H2HadamardClock

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search.Hadamard

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch BinaryResidue
  BatchAdvice RawParityWitnessVerifierTM LocalArithmetization BinaryIrreducible
  LocalCert AdaptiveSATBlocks

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth
  degreeBound selectedParityFieldWidth slots width adviceTapeCount

noncomputable section

variable (A : PolynomialSATBatchDecision) (P Q : Polynomial Nat) (M : Generator) {n : Nat}

abbrev W (A : PolynomialSATBatchDecision) (n : Nat) := width A (limit n)

def copiesNeeded (n : Nat) :=
  P.eval n + (Family.sampleWidth A n + positions A n + W A n)

abbrev Tasks (n : Nat) := Transcript (P.eval n) × Index A n × Assignment A n

theorem enough_copies (n : Nat) : Fintype.card (Tasks A P n) < 2 ^ copiesNeeded A P n := by
  have samp : Fintype.card (Sample A n) = 2 ^ Family.sampleWidth A n := by
    simp [Sample, Dir, Random, Coefficients, ZMod.card, Transcript, Family.sampleWidth, pow_add,
      mul_comm n (arity n), mul_comm (copies n) (seeds A n), pow_mul]
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, samp, Fintype.card_fin]
  simp only [copiesNeeded, pow_add, Assignment, W, Transcript, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right
    (Nat.mul_lt_mul_of_pos_left (Nat.lt_two_pow_self) (by positivity)) (by positivity)) (by positivity)

variable {Z : Type} {s : Z → List Bool} {N : Z → Nat}

theorem copies_timed (hn : Counts s N) : Counts s (fun z => copiesNeeded A P (N z)) :=
  (hn.eval P).add (((Family.sampleWidth_writer A hn).add (positions_writer A hn)).add
    (width_writer A (limit_writer hn)))

def applyPlan (a : Transcript (P.eval n))
    (v : Transcript (budget (W A n) (Q.eval n) (copiesNeeded A P n)))
    (k : Fin (positions A n)) (q : List Bool) (u : Sample A n) : Assignment A n :=
  let f := predict (w := W A n) M (Family.input A a k q u)
  answer (pool (b := copiesNeeded A P n * size (W A n) (Q.eval n))
    (t := size (W A n) (Q.eval n)) f v) q

def program : Family A where
  bits n := P.eval n + budget (W A n) (Q.eval n) (copiesNeeded A P n)
  length hn := (hn.eval P).add (budget_timed (width_writer A (limit_writer hn))
    (hn.eval Q) (copies_timed A P hn))
  generate n b k q v :=
    let p := readPair (m := P.eval n) b
    applyPlan A P Q M p.1 p.2 k q (Family.restore A k v)
  timed := by
    intro X s N hn x hx r hr i hi k hk b hb
    have hw := width_writer A (limit_writer hn)
    have ht := size_timed hw (hn.eval Q)
    have hc := copies_timed A P hn
    obtain ⟨ha, hv⟩ := Writes.blocks
      (n := fun z => budget (W A (N z)) (Q.eval (N z)) (copiesNeeded A P (N z))) (hn.eval P) hb
    have q := occurrence_writer A hn x hx r hr i hi k hk
    have u := Family.restore_writer A hn k hk _ (Family.tape_writer A hn x hx r hr i hi k hk)
    have len : Writes s (fun z => List.replicate (N z) true) := hn
    have slot : Writes s (fun z => List.replicate (k z).val true) := hk
    have input := len.pair (ha.pair (slot.pair (q.pair u)))
    have out := pool_timed M input hw ht (hc.mul ht) _ hv
    exact answer_writer (hc.mul ht) hw out q (fun _ => Uniform.size A _ _ _ _)

def prediction (a : Transcript (P.eval n)) (z : Index A n) : Assignment A n → Bool :=
  predict M (Family.input A a z.2 (occurrence A n (fun _ => true) z.1 z.2) z.1)

def correlated (s : Bool) (a : Transcript (P.eval n)) (z : Index A n) : Prop :=
  ∃ y, valid A z y ∧ bias (Q.eval n) (orient s (prediction A P M a z)) y

def key (a : Transcript (P.eval n))
    (v : Transcript (budget (W A n) (Q.eval n) (copiesNeeded A P n))) :
    (program A P Q M).Key n := pairEquiv _ _ (a, v)

theorem proposed (a : Transcript (P.eval n))
    (v : Transcript (budget (W A n) (Q.eval n) (copiesNeeded A P n))) (z : Index A n) :
    (program A P Q M).propose (fun _ => true) z.1 z.2 (key A P Q M a v) =
      applyPlan A P Q M a v z.2 (occurrence A n (fun _ => true) z.1 z.2) z.1 := by
  simp only [Family.propose, key, program, readPair_pairEquiv, Family.restore_reference]

/-- The advice for decoding is fixed before the predictor key, input
tape and slot. For a given occurrence the correlation can be with any
one of its valid assignments. -/
theorem recover (hp : 0 < Q.eval n) (s : Bool) :
    ∃ v, ∀ a (z : Index A n), correlated A P Q M s a z →
      (program A P Q M).covers (key A P Q M a v) z := by
  obtain ⟨v, ok⟩ := common_pool s (fun i : Tasks A P n => prediction A P M i.1 i.2.1)
    (fun i => i.2.2) hp (enough_copies A P n)
  refine ⟨v, ?_⟩
  rintro a z ⟨y, hy, yes⟩
  obtain ⟨j, hj⟩ := ok (a, z, y) yes
  rw [Family.covers, proposed, valid, applyPlan]
  apply answer_valid
  rw [hit, decide_eq_true_eq]
  refine ⟨j, ?_⟩
  rw [← show readTable (pool (b := copiesNeeded A P n * size (W A n) (Q.eval n))
    (t := size (W A n) (Q.eval n)) (prediction A P M a z) v) j = y from hj] at hy
  exact hy

def edge (n p : Nat) :=
  let G := program A P Q M
  ∀ k, k ≤ p * scale A n * positions A n → ∀ bank : G.Bank n k,
    Fintype.card (Sample A n) < scale A n * eventCount _ (G.leftOver bank) →
    ∃ s a, eventCount _ (G.leftOver bank) ≤
      p * eventCount _ (fun z => G.leftOver bank z ∧ correlated A P Q M s a z)

/-- Decoding costs polynomial time but loses no fraction of the
residual. Candidate assignments are checked before use. -/
theorem rate {p : Nat} (hp : 0 < Q.eval n) (h : edge A P Q M n p) :
    (program A P Q M).rate n p := by
  intro k hk bank large
  obtain ⟨s, a, ha⟩ := h k hk bank large
  obtain ⟨v, ok⟩ := recover A P Q M hp s
  exact ⟨key A P Q M a v, ha.trans (Nat.mul_le_mul_left _ (eventCount_mono fun z hz =>
    ⟨hz.1, ok a z hz.2⟩))⟩

end
end NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search.Hadamard

namespace NPOracle.H2Closure

open Polynomial BitOracleTime RawSATBatch SATQueryCertificate TodaExistential.Timed BitOracleCount
open PaddedBatch PaddedBatch.Uniform PaddedBatch.Uniform.Search

/-- A bias of either sign in the prediction of one random parity of a satisfying
assignment suffices on each covered occurrence. -/
theorem h2_of_assignment_predictions (h : InBPPNPBatch parityLanguage)
    {A : PolynomialSATBatchDecision} (acc : Accurate A) (P Q R : Polynomial Nat)
    (M : Generator) (cut : Nat)
    (ok : ∀ n, cut ≤ n → 0 < Q.eval n ∧ Hadamard.edge A P Q M n (R.eval n)) :
    H2Collapse := by
  apply h2_collapse_npsv h
  exact (advice_of_eventual_rate _ acc R cut fun n hn =>
    Hadamard.rate A P Q M (ok n hn).1 (ok n hn).2).npsv

end NPOracle.H2Closure
