import Theoretical.Primitives.EncodedReceiverChallengeResources
import Theoretical.Primitives.EncodedReceiverChallengeOriginalContext
import Theoretical.Encryption.Encoded.EncodedOriginalPublicT

/-! # Original receiver distinguisher with actual context generation and full T

The point descriptor, source-iO call, Comp/M public generation, raw Fwd witness,
fresh outer first messages, challenge selector and complete public test are one
finite oracle DAG. Neither H nor the bounded decoder receives private context.
-/
noncomputable section
set_option maxHeartbeats 500000
namespace NuSeal.EncodedReceiverChallengeOriginalTest
open EncodedOracleDAG EncodedKEEncryption FiniteRealLaw InnerMatrixScheme
open EncodedOriginalPayload hiding Bits

variable (N : Nat) (hN : 16 ≤ N) {s m : Nat}
  (g : Compiler.EvaluatorGraph s (SourcePaddingCircuit.originalLength N hN) m)
  {r k fg keyWidth codeWidth responseWidth dWidth : Nat}
  {ImageST ImageResponse : Type*}

variable [Fintype ImageST] [Nonempty ImageST] [Fintype ImageResponse]
  {OuterRT OuterST : Type*} [Fintype OuterRT] [Nonempty OuterRT]
  [Fintype OuterST] [Nonempty OuterST]
  (sourceIO : SourcePaddingCircuit.originalExecutable N hN → FiniteRealLaw (Bits s))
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

/-- Reassociate only the existing original public input wires. -/
def publicT (a0 : ℚ) (kappa : Nat) (ha : 0<a0) (hk : 0<kappa) :=
  (EncodedOriginalPublicT.circuit (keyWidth := keyWidth) (codeWidth := codeWidth)
    (responseWidth := responseWidth) (dWidth := dWidth) g N imageOT a0 kappa ha hk).relabel
      (EncodedOriginalPublicGeneration.publicOutputCast g N keyWidth)

def circuit (j : Fin (CompiledPublicData.length g N))
    (a0 : ℚ) (kappa : Nat) (ha : 0<a0) (hk : 0<kappa) :=
  EncodedReceiverChallenge.circuit (EncodedOriginalPublicGeneration.outputLength g N)
    (CompiledPublicData.length g N) keyWidth
    (EncodedReceiverChallengeOriginalContext.circuit N hN g) j
    (publicT (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
      (dWidth := dWidth) N hN g imageOT a0 kappa ha hk)

def semantics := sumSemantics
  (sumSemantics (EncodedReceiverChallengeOriginalContext.semantics N hN g sourceIO)
    (EncodedReceiverChallenge.receiverSemantics outer))
  (EncodedOriginalExtraction.Raw.semantics g N outer gcIO Hraw rawDecode)

def testOnBits (j : Fin (CompiledPublicData.length g N))
    (a0 : ℚ) (kappa : Nat) (ha : 0<a0) (hk : 0<kappa) (challenge : Bits keyWidth) :
    FiniteRealLaw Bool :=
  ((circuit (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
    (dWidth := dWidth) N hN g imageOT j a0 kappa ha hk).eval
      (semantics N hN g sourceIO outer gcIO Hraw rawDecode) challenge).map (fun out => out 0)

/-- Exact original receiver-hybrid endpoint. This has no assumed context-law,
public-generation, Fwd, or complete-T correctness premise. -/
theorem testOnBits_eq (j : Fin (CompiledPublicData.length g N))
    (a0 : ℚ) (kappa : Nat) (ha : 0<a0) (hk : 0<kappa) (challenge : Bits keyWidth) :
    testOnBits N hN g sourceIO outer imageOT gcIO Hraw rawDecode j a0 kappa ha hk challenge =
      ((PublicSourceReduction.recipe
        (fun point => sourceIO ((SourcePaddingCircuit.originalCompiler N hN).compile (.point point)))
        (ConcretePublicModel.publicData g N (Generated.metadata g N))
        (ConcretePublicModel.witness g N (Extra := Generated.Extra g N))).receiverExperiment
          outer.first).challengeTest j
        (PublicExtraction.test (EncodedOriginalPublicT.typedH g N Hraw)
          (EncodedOriginalPublicT.experiment g N outer imageOT gcIO rawDecode)
          (EncodedOriginalPublicT.probes g N outer imageOT gcIO)
          (ConcretePublicModel.verify g N) a0 kappa) challenge := by
  unfold testOnBits circuit semantics
  apply EncodedReceiverChallenge.circuit_refines outer
    (EncodedReceiverChallengeOriginalContext.circuit N hN g)
    (EncodedReceiverChallengeOriginalContext.semantics N hN g sourceIO)
    _ (fun p => EncodedOriginalPublicGeneration.outputBits g N p.1 p.2)
  · exact EncodedReceiverChallengeOriginalContext.context_law N hN g sourceIO Fin.elim0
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

end NuSeal.EncodedReceiverChallengeOriginalTest
