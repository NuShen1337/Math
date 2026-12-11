import Theoretical.Primitives.EncodedReceiverChallengeOriginalTest
import Theoretical.Primitives.EncodedReceiverChallengeOriginalRawContext
import Theoretical.Encryption.Encoded.EncodedOriginalPublicT

/-! # Original receiver distinguisher with actual context generation and full T

The point descriptor, source-iO call, Comp/M public generation, raw Fwd witness,
fresh outer first messages, challenge selector and complete public test are one
finite oracle DAG. Neither H nor the bounded decoder receives private context.
-/
noncomputable section
set_option maxHeartbeats 500000
namespace NuSeal.EncodedReceiverChallengeOriginalRawTest
open EncodedOracleDAG EncodedKEEncryption FiniteRealLaw InnerMatrixScheme
open EncodedOriginalPayload hiding Bits
open EncodedReceiverChallengeOriginalTest

variable (N : Nat) (hN : 16 ≤ N) {s m : Nat}
  (g : Compiler.EvaluatorGraph s (SourcePaddingCircuit.originalLength N hN) m)
  {r k fg keyWidth codeWidth responseWidth dWidth : Nat}
  {ImageST ImageResponse : Type*}

variable [Fintype ImageST] [Nonempty ImageST] [Fintype ImageResponse]
  {OuterRT OuterST : Type*} [Fintype OuterRT] [Nonempty OuterRT]
  [Fintype OuterST] [Nonempty OuterST]
  (sourceIO : QuantumOracleBackend.Primitive (SourcePaddingCircuit.originalDescriptorLength N hN) s)
  (outer : TwoMessageOT OuterRT OuterST (Bits keyWidth) (Bits responseWidth))
  (imageOT : CircuitOT r k fg ImageST ImageResponse)
  (gcIO : Bits (gcWidth (ConcreteKEExtraction.L g N)
    (KE.knownCount (ConcreteKEExtraction.K g N
      (OriginalAlgorithms.repeatCount N * Config.payloadLength (Generated.config g N)))
      (ConcreteKEExtraction.L g N)) r k fg
    (ConcreteKEExtraction.cap g N
      (OriginalAlgorithms.repeatCount N * Config.payloadLength (Generated.config g N)))) →
    FiniteRealLaw (Bits codeWidth))
  (Hraw : Bits (originalPublicWidth g N keyWidth) → FiniteRealLaw (Bits dWidth))
  (rawDecode : Bits (originalPublicWidth g N keyWidth+dWidth) →
    (Fin (OriginalAlgorithms.repeatCount N * Config.payloadLength (Generated.config g N)) →
      Bits (ciphertextLength (ConcreteKEExtraction.L g N)
        (KE.knownCount (ConcreteKEExtraction.K g N
          (OriginalAlgorithms.repeatCount N * Config.payloadLength (Generated.config g N)))
          (ConcreteKEExtraction.L g N)) r codeWidth responseWidth)) → FiniteRealLaw Bool)

def semantics := sumSemantics
  (sumSemantics (EncodedReceiverChallengeOriginalRawContext.semantics N hN g sourceIO)
    (EncodedReceiverChallenge.receiverSemantics outer))
  (EncodedOriginalExtraction.Raw.semantics g N outer gcIO Hraw rawDecode)

def testOnBits (j : Fin (CompiledPublicData.length g N))
    (a0 : ℚ) (kappa : Nat) (ha : 0<a0) (hk : 0<kappa) (challenge : Bits keyWidth) :
    FiniteRealLaw Bool :=
  ((circuit (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
    (dWidth := dWidth) N hN g imageOT j a0 kappa ha hk).eval
      (semantics N hN g sourceIO outer gcIO Hraw rawDecode) challenge).map (fun out => out 0)

/-- The unchanged complete original receiver graph uses the actual raw source
program. Its exact receiver-hybrid endpoint retains every original branch. -/
theorem testOnBits_eq (j : Fin (CompiledPublicData.length g N))
    (a0 : ℚ) (kappa : Nat) (ha : 0<a0) (hk : 0<kappa) (challenge : Bits keyWidth) :
    testOnBits N hN g sourceIO outer imageOT gcIO Hraw rawDecode j a0 kappa ha hk challenge =
      ((PublicSourceReduction.recipe
        (fun point => EncodedReceiverChallengeOriginalRawContext.obfuscate N hN sourceIO
          ((SourcePaddingCircuit.originalCompiler N hN).compile (.point point)))
        (ConcretePublicModel.publicData g N (Generated.metadata g N))
        (ConcretePublicModel.witness g N (Extra := Generated.Extra g N))).receiverExperiment
          outer.first).challengeTest j
        (PublicExtraction.test (EncodedOriginalPublicT.typedH g N Hraw)
          (EncodedOriginalPublicT.experiment g N outer imageOT gcIO rawDecode)
          (EncodedOriginalPublicT.probes g N outer imageOT gcIO)
          (ConcretePublicModel.verify g N) a0 kappa) challenge := by
  unfold testOnBits EncodedReceiverChallengeOriginalTest.circuit semantics
  apply EncodedReceiverChallenge.circuit_refines outer
    (EncodedReceiverChallengeOriginalContext.circuit N hN g)
    (EncodedReceiverChallengeOriginalRawContext.semantics N hN g sourceIO)
    _ (fun p => EncodedOriginalPublicGeneration.outputBits g N p.1 p.2)
  · exact EncodedReceiverChallengeOriginalRawContext.context_law N hN g sourceIO Fin.elim0
  · intro p
    rw [publicT,Circuit.eval_relabel]
    change ((EncodedOriginalPublicT.circuit (keyWidth := keyWidth) (codeWidth := codeWidth)
      (responseWidth := responseWidth) (dWidth := dWidth) g N imageOT a0 kappa ha hk).eval
        (EncodedOriginalExtraction.Raw.semantics g N outer gcIO Hraw rawDecode)
        (Fin.append (EncodedOriginalPublicGeneration.outputBits g N p.1.1 p.1.2)
          (flattenBlocks p.2) ∘ EncodedOriginalPublicGeneration.publicOutputCast g N keyWidth)).map
            (fun out => out 0) = _
    rw [EncodedOriginalPublicGeneration.outputBits_with_outer]
    exact EncodedOriginalPublicT.testOnBits_eq g N outer imageOT gcIO Hraw rawDecode a0 kappa ha hk p

end NuSeal.EncodedReceiverChallengeOriginalRawTest

#print axioms NuSeal.EncodedReceiverChallengeOriginalRawTest.semantics
#print axioms NuSeal.EncodedReceiverChallengeOriginalRawTest.testOnBits
#print axioms NuSeal.EncodedReceiverChallengeOriginalRawTest.testOnBits_eq
