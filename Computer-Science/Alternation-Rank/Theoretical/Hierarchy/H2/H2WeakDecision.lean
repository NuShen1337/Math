import Theoretical.Hierarchy.H2.H2DecisionBoost

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch BinaryResidue
  BatchAdvice RawParityWitnessVerifierTM LocalArithmetization BinaryIrreducible
  LocalCert AdaptiveSATBlocks

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth
  degreeBound selectedParityFieldWidth slots width adviceTapeCount

noncomputable section

namespace Decision

open H2Closure H2Lowness

variable {A : PolynomialSATBatchDecision} {n : Nat} (G : Family A)

variable (P : Polynomial Nat)

def classifier (z : Index A n) (a : G.Key n) :=
  bits G a (fun _ => true) z.1 z.2

def actual (A : PolynomialSATBatchDecision) (z : Index A n) :=
  answerBit (occurrence A n (fun _ => true) z.1 z.2)

def weak (n p : Nat) :=
  Boost.weak (classifier (n := n) G) (actual A) p (4 * positions A n)

def rounds (A : PolynomialSATBatchDecision) (n : Nat) :=
  (P.eval n * (4 * positions A n)) ^ 2

theorem rounds_writer (A : PolynomialSATBatchDecision) {Z : Type} {s : Z → List Bool}
    {N : Z → Nat} (hn : Counts s N) : Counts s (fun z => rounds P A (N z)) := by
  have r := (hn.eval P).mul ((Counts.constant _ 4).mul (positions_writer A hn))
  simpa only [rounds, sq] using r.mul r

variable {b : Nat}

abbrev Packed (n b : Nat) :=
  Transcript (b + (b + b * G.bits n))

def unpack (a : Packed G n b) : Boost.Panel (G.Key n) b :=
  let left := readPair (m := b) (n := b + b * G.bits n) a
  let right := readPair (m := b) (n := b * G.bits n) left.2
  fun j => (left.1 j, right.1 j, readTable right.2 j)

theorem pack (u : Boost.Panel (G.Key n) b) : ∃ a : Packed G n b, unpack G a = u := by
  obtain ⟨k, hk⟩ := table_onto_bits b (G.bits n) (fun j => (u j).2.2)
  obtain ⟨r, hr⟩ := pair_onto_bits b (b * G.bits n) ((fun j => (u j).2.1), k)
  obtain ⟨a, ha⟩ := pair_onto_bits b (b + b * G.bits n) ((fun j => (u j).1), r)
  refine ⟨a, ?_⟩
  simp only [unpack, ha, hr, hk]

def boosted : Family A where
  bits n :=
    let b := rounds P A n
    b + (b + b * G.bits n)
  length hn := by
    have r := rounds_writer P A hn
    exact r.add (r.add (r.mul (G.length hn)))
  generate n a k q v := fun _ =>
    Boost.result (unpack G (b := rounds P A n) a) (fun key => G.generate n key k q v (first A n))
  timed := by
    intro X s N hn x hx r hr i hi k hk a ha
    let B := fun z => rounds P A (N z)
    have hb := rounds_writer P A hn
    obtain ⟨enabled, rest⟩ := Writes.blocks (n := fun z => B z + B z * G.bits (N z)) hb ha
    obtain ⟨flips, keys⟩ := Writes.blocks (n := fun z => B z * G.bits (N z)) hb rest
    have j := Counts.column s B
    let u := fun z => unpack G (b := B z) (a z)
    have part : Tests (rowInput s B) (fun z => (u z.1 z.2).1) :=
      Tests.digit (enabled.row B) (fun z => z.2) j
    have flip : Tests (rowInput s B) (fun z => (u z.1 z.2).2.1) :=
      Tests.digit (flips.row B) (fun z => z.2) j
    have key := Writes.subrow ((G.length hn).row B) (bits := fun z =>
      (readPair (m := B z.1) (n := B z.1 * G.bits (N z.1))
        (readPair (m := B z.1) (n := B z.1 + B z.1 * G.bits (N z.1)) (a z.1)).2).2)
      (keys.row B) (fun z => z.2) j
    have gen := G.timed (hn.row B) (fun z => x z.1) (hx.row B)
      (fun z => r z.1) (hr.row B) (fun z => i z.1) (hi.row B)
      (fun z => k z.1) (hk.row B) (fun z => (u z.1 z.2).2.2) key
    have out := Tests.digit gen (fun z => first A (N z.1)) (Counts.constant _ 0)
    let f (z) (a' : G.Key (N z)) :=
      G.propose (x z) ((Decode.row A (N z) (r z)).1 (i z)) (k z) a' (first A (N z))
    have count (t : Bool) : Counts s (fun z => Boost.ballots (u z) (f z) t) :=
      Counts.bits hb (fun z j => Boost.supports (u z j) (f z) t)
        (part.and ((flip.xor out).beq (Tests.fixed _ t)))
    apply Writes.digits (width_writer A (limit_writer hn))
    exact ((count false).lt (count true)).row (fun z => width A (limit (N z)))

private theorem errors_eq (a : Packed G n (rounds P A n)) :
    error (boosted G P) (n := n) a =
      Boost.wrong (classifier G) (actual A) (unpack G a) := rfl

theorem reduce (hp : 0 < P.eval n) (hw : weak G n (P.eval n)) :
    ∃ a : (boosted G P).Key n, accurate (boosted G P) a := by
  have ex : ∃ u : Boost.Panel (G.Key n) (rounds P A n),
      4 * positions A n * eventCount _ (Boost.wrong (classifier G) (actual A) u) ≤
        Fintype.card (Index A n) := Boost.amplify (classifier G) (actual A) hp hw
  obtain ⟨u, ok⟩ := ex
  obtain ⟨a, ha⟩ := pack G u
  refine ⟨a, ?_⟩
  unfold accurate
  rw [errors_eq, ha]
  have pos : 0 < positions A n := by
    have hh : 0 < selectedParityFieldWidth n := by
      rw [selectedParityFieldWidth]
      exact BinarySumCheckField.width_pos _ _
    unfold positions parityRepeats amplificationCopies parityErrorDenominator slots
    positivity
  rw [Fintype.card_prod, Fintype.card_fin, mul_comm (Fintype.card _),
    mul_comm 4, mul_assoc] at ok
  exact Nat.le_of_mul_le_mul_left ok pos

theorem weak_of_exact {a : G.Key n} (ok : ∀ z, ¬ error G a z) : weak G n 1 := by
  intro b _ u w _
  refine ⟨false, a, ?_⟩
  have yes (z : Index A n) : Boost.hit (classifier G) (actual A) false a z := by
    rw [Boost.hit, Bool.false_xor]
    exact not_ne_iff.mp (ok z)
  simp [Boost.score]
  exact Finset.sum_le_sum fun z _ => le_of_eq (ite_eq_left (yes z)).symm

/-- One reweighting with polynomially bounded integer weights on the
reference queries defeats every fixed key in both orientations. -/
def hard (n p : Nat) :=
  ∃ w : Index A n → Nat,
    (∀ z, w z ≤ p * (4 * positions A n) + (p * (4 * positions A n)) ^ 2) ∧
    p * Fintype.card (Index A n) < ∑ z, w z ∧
    ∀ s a, 2 * p * Boost.score (classifier G) (actual A) w s a < (p + 1) * (∑ z, w z)

theorem hard_of_failure {p : Nat} (fail : ¬ weak G n p) : hard G n p :=
  Boost.hard_weights (classifier G) (actual A) fail

end Decision
end
end NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search

namespace NPOracle.H2Closure

open Polynomial BitOracleTime SATQueryCertificate RawSATBatch TodaExistential.Timed BitOracleCount
open PaddedBatch PaddedBatch.Uniform PaddedBatch.Uniform.Search

variable {A : PolynomialSATBatchDecision}

/-- On one distribution per length, an inverse-polynomial advantage
over a coin flip under successive reweightings suffices to recover
every satisfiable occurrence, including those of probability zero
under the later weights. -/
theorem program_of_weak_decision (acc : Accurate A) (G : Family A)
    (P : Polynomial Nat) (cut : Nat)
    (weak : ∀ n, cut ≤ n → 0 < P.eval n ∧ Decision.weak G n (P.eval n)) :
    ∃ (R : Polynomial Nat) (M : Generator), (Family.ofProgram A R M).Exact :=
  program_of_slot_decision acc (Decision.boosted G P) cut fun n ge =>
    Decision.reduce G P (weak n ge).1 (weak n ge).2

theorem weak_decision_iff_sat (A : PolynomialSATBatchDecision) (acc : Accurate A) :
    (∃ (G : Family A) (P : Polynomial Nat) (cut : Nat),
      ∀ n, cut ≤ n → 0 < P.eval n ∧ Decision.weak G n (P.eval n)) ↔
        DeterministicAdvice CircuitSATGeneratorTM.SAT := by
  constructor
  · rintro ⟨G, P, cut, weak⟩
    exact (slot_decision_iff_sat A acc).mp ⟨Decision.boosted G P, cut,
      fun n ge => Decision.reduce G P (weak n ge).1 (weak n ge).2⟩
  · intro sat
    obtain ⟨D⟩ := sat.bounded
    refine ⟨Decision.fromSAT A D, 1, 0, fun n _ => ?_⟩
    obtain ⟨a, ok⟩ := Decision.exact_sat A D n
    rw [eval_one]
    exact ⟨by decide, Decision.weak_of_exact _ ok⟩

theorem h2_of_weak_decision (h : InBPPNPBatch parityLanguage)
    (acc : Accurate A) (G : Family A) (P : Polynomial Nat) (cut : Nat)
    (weak : ∀ n, cut ≤ n → 0 < P.eval n ∧ Decision.weak G n (P.eval n)) : H2Collapse :=
  h2_of_slot_decision h acc (Decision.boosted G P) cut fun n ge =>
    Decision.reduce G P (weak n ge).1 (weak n ge).2

theorem parity_hard_weights (h : InBPPNPBatch parityLanguage) (fail : ¬ H2Collapse) :
    ∃ A : PolynomialSATBatchDecision, Accurate A ∧
      ∀ (G : Family A) (P : Polynomial Nat) (cut : Nat),
        ∃ n ≥ cut, Decision.hard G n (P.eval n + 1) := by
  obtain ⟨A, acc, _⟩ := parity_advice h
  refine ⟨A, acc, fun G P cut => ?_⟩
  by_contra! no
  apply fail
  refine h2_of_weak_decision h acc G (P + 1) cut fun n le => ?_
  rw [eval_add, eval_one]
  exact ⟨Nat.succ_pos _, Classical.byContradiction fun bad =>
    no n le (Decision.hard_of_failure G bad)⟩

end NPOracle.H2Closure
