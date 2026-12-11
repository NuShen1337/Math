import Theoretical.Hierarchy.H2.H2PolarityEnumeration
import Theoretical.Hierarchy.H2.H2PanelCompile

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search.Family

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch BinaryResidue
  BatchAdvice RawParityWitnessVerifierTM LocalArithmetization BinaryIrreducible
  LocalCert AdaptiveSATBlocks Panel.Trainer

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth
  degreeBound selectedParityFieldWidth slots width adviceTapeCount

noncomputable section

variable {A : PolynomialSATBatchDecision} (G : Family A)

private structure Task (A : PolynomialSATBatchDecision) (P : Polynomial Nat) where
  n : Nat
  a : Transcript (P.eval n)
  z : Index A n

private def source {P : Polynomial Nat} (d : Task A P) :=
  input A d.a d.z.2 (Polarity.queryAt A d.z) d.z.1

private theorem timed_raw (P : Polynomial Nat) (fits : ∀ n, G.bits n ≤ P.eval n) :
    Writes (@source A P) (fun d => List.ofFn (G.propose (fun _ => true)
      d.z.1 d.z.2 (padCoinPrefix (fits d.n) d.a))) := by
  let s := @source A P
  obtain ⟨hn, h⟩ := read_frame (w := fun d : Task A P => List.replicate d.n true)
    (r := fun d => frame (List.ofFn d.a) (frame (List.replicate d.z.2.val true)
      (frame (Polarity.queryAt A d.z) (tape A d.z.1)))) (Writes.input s)
  obtain ⟨ha, h'⟩ := read_frame (w := fun d : Task A P => List.ofFn d.a)
    (r := fun d => frame (List.replicate d.z.2.val true)
      (frame (Polarity.queryAt A d.z) (tape A d.z.1))) h
  obtain ⟨hk, h''⟩ := read_frame (w := fun d : Task A P => List.replicate d.z.2.val true)
    (r := fun d => frame (Polarity.queryAt A d.z) (tape A d.z.1)) h'
  obtain ⟨_, hv⟩ := read_frame (w := fun d : Task A P => Polarity.queryAt A d.z)
    (r := fun d => tape A d.z.1) h''
  have len : Counts s Task.n := hn
  have key := prefix_writer (G.length len) (fun d => fits d.n) (fun d => d.a) ha
  let i := fun d : Task A P => (⟨0, (positions_trials_pos A d.n).2⟩ : Fin (trials A d.n))
  have hr := repeated_timed len (fun d => d.z.1) hv
  have pred := G.timed len (fun _ _ => true) (Writes.digits len _ (Tests.fixed _ true))
    (fun d => repeated d.z.1) hr i (Counts.constant s 0)
    (fun d => d.z.2) hk _ key
  exact pred.eq fun d => by simp only [repeated_at, propose]

/-- One machine for every length. Its input contains the raw tape, slot
and actual query. A prefix of the parameter is passed to the given family. -/
theorem compile_raw :
    ∃ (P : Polynomial Nat) (M : Generator), ∀ n, ∃ key : Transcript (P.eval n) → G.Key n,
      Function.Surjective key ∧ ∀ a (z : Index A n),
        (ofProgram A P M).propose (fun _ => true) z.1 z.2 a =
          G.propose (fun _ => true) z.1 z.2 (key a) := by
  obtain ⟨P, fits⟩ := unary_bound (f := G.bits)
    (G.length (Writes.input (id : List Bool → List Bool)).length)
  obtain ⟨M, ok⟩ := G.timed_raw P fits
  refine ⟨P, M, fun n => ⟨padCoinPrefix (fits n), prefix_onto (fits n), fun a z => ?_⟩⟩
  change Transcript (P.eval n) at a
  refine (program_reference A P M a z.1 z.2).trans ?_
  have h : M.generate (input A a z.2 (Polarity.queryAt A z) z.1) =
      List.ofFn (G.propose (fun _ => true) z.1 z.2 (padCoinPrefix (fits n) a)) :=
    ok ⟨n,a,z⟩
  funext j
  unfold Polarity.queryAt at h
  simp only [output, h, List.getElem?_ofFn,
    dite_eq_left j.isLt, Option.getD_some]

theorem rate_to_raw {F : Family A} {n p : Nat} (key : F.Key n → G.Key n)
    (onto : Function.Surjective key)
    (eq : ∀ a (z : Index A n), F.propose (fun _ => true) z.1 z.2 a =
      G.propose (fun _ => true) z.1 z.2 (key a)) (rateG : G.rate n p) : F.rate n p := by
  intro k small bank big
  obtain ⟨b, hb⟩ := H2Lowness.table_onto_bits k (G.bits n)
    (fun i => key (readTable bank i))
  have same : G.leftOver b = F.leftOver bank := by
    funext z
    simp only [leftOver, covers, hb, eq]
  rw [← same] at big
  obtain ⟨a, enough⟩ := rateG k small b big
  obtain ⟨u, hu⟩ := onto a
  refine ⟨u, ?_⟩
  simpa only [same, covers, eq, hu] using enough

theorem raw_program :
    ∃ (P : Polynomial Nat) (M : Generator), ∀ n,
      (∀ p, G.rate n p → (ofProgram A P M).rate n p) ∧
      ∀ a, ∃ a' : G.Key n, ∀ z : Index A n, (ofProgram A P M).covers a z ↔ G.covers a' z := by
  obtain ⟨P, M, h⟩ := G.compile_raw
  refine ⟨P, M, fun n => ?_⟩
  obtain ⟨key, onto, eq⟩ := h n
  exact ⟨fun _ => G.rate_to_raw key onto eq, fun a => ⟨key a, fun z =>
    by simp only [covers, eq]⟩⟩

theorem raw_guarantee (q : Nat → Nat) (S : ∀ n, Index A n → Prop)
    (rateG : ∀ n, G.rate n (q n))
    (all : ∀ n a z, S n z → G.covers a z) :
    ∃ (P : Polynomial Nat) (M : Generator), ∀ n,
      (∀ a z, S n z → (ofProgram A P M).covers a z) ∧
      (ofProgram A P M).meanRate n (q n) := by
  obtain ⟨P,M,prog⟩ := G.raw_program
  refine ⟨P, M, fun n => ⟨?_, ((ofProgram A P M).mean_iff_rate _).mpr ((prog n).1 _ (rateG n))⟩⟩
  intro a z h
  obtain ⟨a', ha⟩ := (prog n).2 a
  exact (ha z).mpr (all n a' z h)

end
end NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search.Family

namespace NPOracle.H2Closure

open Polynomial BitOracleTime SATQueryCertificate RawSATBatch TodaExistential.Timed BitOracleCount
open PaddedBatch PaddedBatch.Uniform PaddedBatch.Uniform.Search

private theorem solved (A : PolynomialSATBatchDecision) (B : Polynomial Nat) (n : Nat)
    (a : (Polarity.enumerate A B (Family.sampled A)).Key n) (z : Index A n)
    (hz : (∃ y, valid A z y) ∧ 2 ^ Polarity.count (Polarity.queryAt A z) ≤ B.eval n + 1) :
    (Polarity.enumerate A B (Family.sampled A)).covers a z := by
  change (Family.sampled A).Key n at a
  exact Polarity.enumerate_small A B (Family.sampled A) a z hz.1 hz.2

/-- The time budget is arbitrary but polynomial. Every parameter of
the same raw machine solves the small mixed cores. The rate in the
second clause applies to the entire residual, including larger cores. -/
theorem parity_mixed_program (h : InBPPNPBatch parityLanguage) :
    ∃ A : PolynomialSATBatchDecision, Accurate A ∧
      ∀ B : Polynomial Nat, ∃ (P : Polynomial Nat) (M : Generator), ∀ n,
        (∀ a, ∀ z : Index A n, (∃ y, valid A z y) ∧
          2 ^ Polarity.count (Polarity.queryAt A z) ≤ B.eval n + 1 →
          (Family.ofProgram A P M).covers a z) ∧
        (Family.ofProgram A P M).meanRate n
          (2 ^ (Polarity.limitMixed (width A (limit n)) - Polarity.saved B n)) := by
  obtain ⟨A, acc, work⟩ := parity_mixed_rate h
  refine ⟨A, acc, fun B => ?_⟩
  exact (Polarity.enumerate A B (Family.sampled A)).raw_guarantee
    (fun n => 2 ^ (Polarity.limitMixed (width A (limit n)) - Polarity.saved B n))
    (fun n z => (∃ y, valid A z y) ∧
      2 ^ Polarity.count (Polarity.queryAt A z) ≤ B.eval n + 1) (work B) (solved A B)

end NPOracle.H2Closure
