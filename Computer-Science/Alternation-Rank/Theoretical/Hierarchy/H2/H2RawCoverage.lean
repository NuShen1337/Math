import Theoretical.Hierarchy.H2.H2RawGenerator

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch BinaryResidue
  BatchAdvice RawParityWitnessVerifierTM LocalArithmetization BinaryIrreducible
  LocalCert AdaptiveSATBlocks

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth
  degreeBound selectedParityFieldWidth slots width adviceTapeCount

noncomputable section

namespace Family

open H2Closure
open H2Closure.FirstAssignment (cap code)

variable (A : PolynomialSATBatchDecision) (P : Polynomial Nat) {n : Nat}

private structure Data where
  n : Nat
  a : Transcript (P.eval n)
  k : Fin (positions A n)
  q : BoundedWord (width A (limit n))
  v : Sample A n

private def src (d : Data A P) := input A d.a d.k d.q.val d.v

variable {L : List Bool → Prop} (D : DeterministicAdvice.Bounded L)

private theorem compile
    (bound : ∀ n, D.size (cap (width A (limit n))) ≤ P.eval n) :
    Writes (src A P) (fun d => List.ofFn
      (recover D (padCoinPrefix (bound d.n) d.a) d.q (preference A d.k d.q.val d.v))) := by
  obtain ⟨hn, rest⟩ := read_frame (w := fun d : Data A P => List.replicate d.n true)
    (r := fun d => frame (List.ofFn d.a) (frame (List.replicate d.k.val true)
      (frame d.q.val (tape A d.v)))) (Writes.input (src A P))
  obtain ⟨ha, rest'⟩ := read_frame (w := fun d : Data A P => List.ofFn d.a)
    (r := fun d => frame (List.replicate d.k.val true) (frame d.q.val (tape A d.v))) rest
  obtain ⟨hk, rest''⟩ := read_frame (w := fun d : Data A P => List.replicate d.k.val true)
    (r := fun d => frame d.q.val (tape A d.v)) rest'
  obtain ⟨hq, hv⟩ := read_frame (w := fun d : Data A P => d.q.val) (r := fun d => tape A d.v) rest''
  have len : Counts (src A P) Data.n := hn
  have hw := width_writer A (limit_writer len)
  have size := D.clock (((Counts.constant _ 5).mul hw).add (Counts.constant _ 2))
  have key := prefix_writer size (fun d => bound d.n) (fun d => d.a) ha
  have pref := preference_writer A len (fun d => d.k) hk _ hq (fun d => d.v) hv
  exact recover_timed D hw _ key (fun d => d.q) hq _ pref

/-- Even with a concrete uniform bit machine and a polynomial key,
a solver for all samples can be compiled from deterministic advice. -/
theorem program_of_advice (h : DeterministicAdvice BitOracleCount.parityLanguage) :
    ∃ (P : Polynomial Nat) (M : Generator), (ofProgram A P M).Exact := by
  obtain ⟨L, hL, spec⟩ := FirstAssignment.language
  obtain ⟨D⟩ := (h.ph (sigma_two_ph hL)).bounded
  have hn := (Writes.input (id : List Bool → List Bool)).length
  have hw := width_writer A (limit_writer hn)
  obtain ⟨P, hp⟩ := unary_bound (f := fun n => D.size (cap (width A (limit n))))
    (D.clock (((Counts.constant _ 5).mul hw).add (Counts.constant _ 2)))
  obtain ⟨M, hM⟩ := compile A P D hp
  refine ⟨P, M, fun n => ?_⟩
  obtain ⟨a, ok⟩ := recover_all D spec (width A (limit n))
  obtain ⟨c, hc⟩ := prefix_onto (hp n) a
  refine ⟨c, fun x u k sat => ?_⟩
  let q : BoundedWord (width A (limit n)) := ⟨occurrence A n x u k, size A n x u k⟩
  let v := restore A k (view A x u k)
  have eq : M.generate (input A c k q.val v) =
      List.ofFn (recover D (padCoinPrefix (hp n) c) q (preference A k q.val v)) :=
    hM ⟨n, c, k, q, v⟩
  rw [hc] at eq
  have out : output A M c k q.val v = recover D a q (preference A k q.val v) := by
    funext i
    simp [output, eq, i.isLt]
  have yes := (ok q (preference A k q.val v) sat).1
  rw [← out] at yes
  exact yes

variable {A} (G : Family A)

/-- The program may draw fresh independent coins for each occurrence.
The distribution on keys may depend on the residual bank. -/
def meanRate (n p : Nat) :=
  ∀ k, k ≤ p * scale A n * positions A n → ∀ bank : G.Bank n k,
    Fintype.card (Sample A n) < scale A n * eventCount _ (G.leftOver bank) →
    ∃ (d : Nat) (draw : Transcript d → G.Key n),
      Fintype.card (Transcript d) * eventCount _ (G.leftOver bank) ≤
        p * ∑ r, eventCount _ (fun z => G.leftOver bank z ∧ G.covers (draw r) z)

theorem mean_iff_rate (p : Nat) : G.meanRate n p ↔ G.rate n p := by
  constructor
  · intro mean k hk bank large
    obtain ⟨d, draw, ok⟩ := mean k hk bank large
    let f := fun r => eventCount _ (fun z => G.leftOver bank z ∧ G.covers (draw r) z)
    obtain ⟨r, _, best⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
    refine ⟨draw r, ?_⟩
    apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := Transcript d))
    rw [mul_left_comm]
    have upper : ∑ j, f j ≤ Fintype.card (Transcript d) * f r :=
      (Finset.sum_le_sum fun j hj => best j hj).trans_eq (by simp)
    exact ok.trans (Nat.mul_le_mul_left _ upper)
  · intro rate k hk bank large
    obtain ⟨a, ha⟩ := rate k hk bank large
    refine ⟨0, fun _ => a, ?_⟩
    simpa [Transcript] using ha

end Family
end
end NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search

namespace NPOracle.H2Closure

open Polynomial BitOracleTime BitEmit RawSATBatch TodaExistential.Timed BitOracleCount
  SATQueryCertificate
open PaddedBatch PaddedBatch.Uniform PaddedBatch.Uniform.Search

/-- Allowing finitely many exceptions, an arbitrary polynomial-time
program on the unmodified reference tape, and independent coins still
gives exactly the deterministic advice condition. -/
theorem raw_rate_iff (A : PolynomialSATBatchDecision) (acc : Accurate A) :
    (∃ (P : Polynomial Nat) (M : Generator) (Q : Polynomial Nat) (cut : Nat),
      ∀ n, cut ≤ n → (Family.ofProgram A P M).meanRate n (Q.eval n)) ↔
        DeterministicAdvice parityLanguage := by
  constructor
  · rintro ⟨P, M, Q, cut, h⟩
    exact advice_of_eventual_rate _ acc Q cut fun n hn =>
      ((Family.ofProgram A P M).mean_iff_rate _).mp (h n hn)
  · intro h
    obtain ⟨P, M, ok⟩ := Family.program_of_advice A h
    refine ⟨P, M, 1, 0, fun n _ => ?_⟩
    rw [eval_one, Family.mean_iff_rate]
    exact ok.rate n

/-- Failure of deterministic advice forces arbitrarily long obstructions
for every program and polynomial rate, even with access to the whole
reference sample. -/
theorem raw_rate_obstruction (h : InBPPNPBatch parityLanguage)
    (hard : ¬ DeterministicAdvice parityLanguage) :
    ∃ A : PolynomialSATBatchDecision, Accurate A ∧
      ∀ (P : Polynomial Nat) (M : Generator) (Q : Polynomial Nat) (cut : Nat),
        ∃ n, cut ≤ n ∧ ¬ (Family.ofProgram A P M).meanRate n (Q.eval n) := by
  obtain ⟨A, acc, _⟩ := parity_advice h
  refine ⟨A, acc, fun P M Q cut => ?_⟩
  by_contra! good
  exact hard ((raw_rate_iff A acc).mp ⟨P, M, Q, cut, good⟩)

/-- The batch assumption supplies an accurate machine. The explicit
XOR program has a guaranteed rate even without a density assumption. -/
theorem parity_sampled_rate (h : InBPPNPBatch parityLanguage) :
    ∃ A : PolynomialSATBatchDecision, Accurate A ∧
      ∀ n, (Family.sampled A).rate n (2 ^ width A (limit n)) := by
  obtain ⟨A, acc, _⟩ := parity_advice h
  refine ⟨A, acc, fun n k _ bank _ => ?_⟩
  exact Family.sampled_lower_bound A ((Family.sampled A).leftOver bank) (fun _ hz => hz.1)

/-- Choosing the batch implementation as well as the search program
does not weaken the implication. Under the original hypothesis, this
rate would give deterministic advice for every PH language. -/
theorem parity_generator_criterion (h : InBPPNPBatch parityLanguage) :
    (∃ A : PolynomialSATBatchDecision, Accurate A ∧
      ∃ (P : Polynomial Nat) (M : Generator) (Q : Polynomial Nat) (cut : Nat),
        ∀ n, cut ≤ n → (Family.ofProgram A P M).meanRate n (Q.eval n)) ↔
          ∀ L, InPH L → DeterministicAdvice L := by
  constructor
  · rintro ⟨A, acc, ok⟩ _ hL
    exact ((raw_rate_iff A acc).mp ok).ph hL
  · intro all
    obtain ⟨A, acc, _⟩ := parity_advice h
    refine ⟨A, acc, (raw_rate_iff A acc).mpr (all _ ?_)⟩
    rw [(batch_equalities h).1]
    exact h

theorem h2_of_raw_rate (h : InBPPNPBatch parityLanguage)
    (A : PolynomialSATBatchDecision) (acc : Accurate A) (P : Polynomial Nat)
    (M : Generator) (Q : Polynomial Nat) (cut : Nat)
    (rate : ∀ n, cut ≤ n → (Family.ofProgram A P M).meanRate n (Q.eval n)) : H2Collapse :=
  h2_collapse_npsv h ((raw_rate_iff A acc).mp ⟨P, M, Q, cut, rate⟩).npsv

end NPOracle.H2Closure
