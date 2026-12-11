import Theoretical.Transfer.OriginalOuterCorrectnessHonest
import Theoretical.Encryption.InnerMatrixReliability

/-! # Reliability of the full original finite scheme

The original full KeyGen is never restricted or resampled. At each supported
honest key, matching outer OT state recovers the exact repeated M payload.
The inner bound is proved for the genuine finite tapes. Perfect primitive
functionality is explicit; no separate KE/GC correctness premise is added.
-/
namespace NuSeal.OriginalSchemeReliability
open FiniteRealLaw ConcreteKEExtraction OriginalAlgorithms OriginalOuterCorrectness

variable (N : Nat) (hN : 16≤N) {s m : Nat}
  (g : Compiler.EvaluatorGraph s (SourcePaddingCircuit.originalLength N hN) m)
  {OuterRT OuterST OuterK Response ImageST ImageResponse Code : Type*}
  [Fintype OuterRT] [Nonempty OuterRT]
  [Fintype OuterST] [Nonempty OuterST] [Fintype Response] [Fintype Code]
  {r k fg : Nat}
  (sourceIO : SourcePaddingCircuit.originalExecutable N hN → FiniteRealLaw (CompiledPublicData.Code s))
  (hSource : SourceIOCorrect (SourcePaddingCircuit.originalCompiler N hN).run sourceIO
    (CompiledSourceRecovery.execute g))
  (outer : TwoMessageOT OuterRT OuterST OuterK Response)
  (imageOT : CircuitOT r k fg ImageST ImageResponse)
  (gcIO : GCExecutable g N (payloadLength N hN g) r k fg → FiniteRealLaw Code)
  (execute : Code → GarblingCircuit.Raw (arity g N (payloadLength N hN g)) r → Option (Option Bool))
  (hGC : Garbling.IOPrimitiveCorrect GarblingCircuit.runOption gcIO execute)

include hSource hGC

/-- Fixed-key honest reliability: the exact original encryption and full
private decoder retain all finite sampler noise and introduce no outer loss. -/
theorem honestKey_error_le (sample : FullSample N hN g OuterRT)
    (hs : 0 < (fullKeyGen N hN g sourceIO).weight sample) (b : Bool) :
    (encryptionLaw N hN g outer imageOT gcIO
      (publicProjection N hN g outer.first sample) b).prob
        (fun ct => honestDecrypt N hN g outer execute sample ct ≠ some b) ≤
      Real.exp (-(InnerMatrixScheme.reliableRepetitions N : ℝ)/8) := by
  rw [← prob_map _ (honestDecrypt N hN g outer execute sample) (fun result => result ≠ some b)]
  rw [honestDecrypt_law N hN g sourceIO hSource outer imageOT gcIO execute hGC sample hs b,
    prob_map]
  have hp := CompiledPublicStatementHonest.pointCode_accepts g
    (SourcePaddingCircuit.originalVerify N hN) (SourcePaddingCircuit.originalCompiler N hN)
    sourceIO hSource sample.1 sample.2.1
    (fullKeyGen_source_supported N hN g sourceIO sample hs)
  have he := InnerMatrixScheme.Generated.every_tape_error_lt_quarter g N
    (fun i => SourceEncoding.bitToBool (sample.1 i)) sample.2.1
    (sample.2.2.1,sample.2.2.2.1) hp b
  exact InnerMatrixScheme.repeated_error_le _ (InnerMatrixScheme.Generated.config_fits g N)
    _ (InnerMatrixScheme.reliableRepetitions_odd N) _ _ b he.le

/-- Every supported complete honest key has strict original 2^-N error. -/
theorem honestKey_error_lt (sample : FullSample N hN g OuterRT)
    (hs : 0 < (fullKeyGen N hN g sourceIO).weight sample) (b : Bool) :
    (encryptionLaw N hN g outer imageOT gcIO
      (publicProjection N hN g outer.first sample) b).prob
        (fun ct => honestDecrypt N hN g outer execute sample ct ≠ some b) < ((2 : ℝ)^N)⁻¹ :=
  (honestKey_error_le N hN g sourceIO hSource outer imageOT gcIO execute hGC sample hs b).trans_lt
    (InnerMatrixScheme.reliableRepetitions_exp_bound N)

/-- Averaging over every branch of the true full KeyGen adds no correctness
loss; zero-weight branches are irrelevant by nonnegative expectation algebra. -/
theorem fullHonestLaw_error_le (b : Bool) :
    (fullHonestLaw N hN g sourceIO outer imageOT gcIO execute b).prob
      (fun result => result ≠ some b) ≤
        Real.exp (-(InnerMatrixScheme.reliableRepetitions N : ℝ)/8) := by
  rw [fullHonestLaw, prob, expect_bind]
  simp only [expect_map]
  change (fullKeyGen N hN g sourceIO).expect (fun sample =>
    (encryptionLaw N hN g outer imageOT gcIO (publicProjection N hN g outer.first sample) b).prob
      (fun ct => honestDecrypt N hN g outer execute sample ct ≠ some b)) ≤ _
  rw [← expect_const (fullKeyGen N hN g (OuterRT := OuterRT) sourceIO)
    (Real.exp (-(InnerMatrixScheme.reliableRepetitions N : ℝ)/8))]
  exact expect_mono_on_support _ (fun sample hs =>
    honestKey_error_le N hN g sourceIO hSource outer imageOT gcIO execute hGC sample hs b)

/-- Full original finite-scheme correctness, conditional only on perfect
source/GC iO functionality and the OT record's original perfect correctness. -/
theorem fullHonestLaw_error_lt (b : Bool) :
    (fullHonestLaw N hN g sourceIO outer imageOT gcIO execute b).prob
      (fun result => result ≠ some b) < ((2 : ℝ)^N)⁻¹ :=
  (fullHonestLaw_error_le N hN g sourceIO hSource outer imageOT gcIO execute hGC b).trans_lt
    (InnerMatrixScheme.reliableRepetitions_exp_bound N)

end NuSeal.OriginalSchemeReliability
