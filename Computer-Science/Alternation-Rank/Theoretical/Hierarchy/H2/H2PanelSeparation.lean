import Theoretical.Hierarchy.H2.H2PanelAssignment
import Theoretical.Hierarchy.H2.H2PinnedLowerBound
import Theoretical.Hierarchy.H2.H2RawCoverage

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search.Panel

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch BinaryResidue
  BatchAdvice RawParityWitnessVerifierTM LocalArithmetization BinaryIrreducible
  LocalCert AdaptiveSATBlocks BinarySumCheckField

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth
  degreeBound selectedParityFieldWidth slots width adviceTapeCount

noncomputable section

variable {A : PolynomialSATBatchDecision} {n b : Nat}

open Pinned

theorem blind_offsets (starts : Starts A) (n : Nat) : Blind A (offsets A) n := by
  intro d a r t j hj
  have eq (u : Sample A n) (k : Fin (positions A n)) :
      (offsets A).propose (fun _ => true) u k a =
        (Family.sampled A).propose (fun _ => true) u k
          (readTable (m := positions A n) (n := width A (limit n)) a k) := by
    unfold Family.propose offsets Family.sampled
    rfl
  rw [eq, eq]
  exact blind_sampled A starts n d _ r t j hj

/-- Uniform marginals do not justify redrawing the key independently.
The *same* program has polynomial coverage with paired training labels,
yet fails every eventual polynomial rate with independently drawn keys. -/
theorem parity_pairing_gap (h : InBPPNPBatch BitOracleCount.parityLanguage) :
    ∃ (B : PolynomialSATBatchDecision) (P : Polynomial Nat), Accurate B ∧
      (∀ (n : Nat) (y : Transcript n), (fun _ => true) ≠ y →
        ∃ keys : Sample B n → (offsets B).Key n,
          ∀ R : Index B n → Prop, (∀ z, R z → ∃ a, valid B z a) →
            ∃ s, eventCount _ R ≤ P.eval n * eventCount _ (pairedHits y R keys s)) ∧
      (∀ n (a : (offsets B).Key n),
        2 ^ n * eventCount (Sample B n) (fun u => (offsets B).covers a (u, firstSlot B n)) ≤
          Fintype.card (Sample B n)) ∧
      ∀ (Q : Polynomial Nat) (cut : Nat), ∃ n ≥ cut, ¬ (offsets B).meanRate n (Q.eval n) := by
  obtain ⟨B, acc, _, _, _, starts⟩ := H2Closure.parity_pinned_batch h
  obtain ⟨P, bound⟩ := scalar_bound
  refine ⟨B, P, acc, ?_, fun n a => blind_bound starts (blind_offsets starts n) a, ?_⟩
  · intro n y ne
    obtain ⟨keys, use⟩ := paired_coverage (A := B) y ne
    refine ⟨keys, fun R sat => ?_⟩
    obtain ⟨s, best⟩ := use R sat
    exact ⟨s, best.trans (Nat.mul_le_mul_right _ (bound n))⟩
  · intro Q cut
    obtain ⟨n, ge, hn⟩ := no_eventual_rate starts (blind_offsets starts) Q cut
    exact ⟨n, ge, fun h => hn (((offsets B).mean_iff_rate _).mp h)⟩

end
end NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search.Panel
