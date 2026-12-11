import Theoretical.Recovery.EquivalentKeyNativeEncryptionGeneric

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option maxRecDepth 4096
noncomputable section
namespace NuSeal.EquivalentKeyNativeEncryption
open EncodedOracleDAG FiniteRealLaw WrapperResources

namespace Original

theorem input_eq {L known keyWidth : Nat} (keys : Fin L → Bits keyWidth) (x : Bits known) :
    EncodedCommonOracle.encryptionInput true (EncodedOriginalPayload.flattenBlocks keys) x =
      EncodedKEEncryption.guardedInput true keys x := rfl

attribute [local irreducible] GarblingCircuit.descriptionLength
  InnerMatrixScheme.Generated.config InnerMatrixScheme.Config.payloadLength
  EncodedOracleDAG.sumSignature
open EncodedOriginalQuantumPrograms
open EncodedOriginalPayload hiding Bits

variable {s a m N r k fg outerRT outerST keyWidth codeWidth responseWidth : Nat}
  (g : Compiler.EvaluatorGraph s a m)

/-- Discard only the already-retained context after actual public preprocessing. -/
def preprocessing : NandArithmetic.Circuit (originalPublicWidth g N keyWidth+0)
    ((ConcreteKEExtraction.L g N*keyWidth)+(knownWidth g N+knownWidth g N)) :=
  (EncodedOriginalPublicPreprocessing.circuit g N (payloadWidth g N) keyWidth 0).mapOutput
    Generic.discardContext

theorem preprocessing_eval (pub : OriginalPublic g N keyWidth) (d : Bits 0) :
    (preprocessing (keyWidth := keyWidth) g).eval (encodePublicDescription g N keyWidth pub d) =
      Fin.append (flattenBlocks pub.2)
        (Fin.append (KE.queryKnownInput (Lw := ConcreteKEExtraction.L g N)
          (ConcretePublicModel.statement g N (payloadWidth g N) pub) (.inl false))
        (KE.queryKnownInput (Lw := ConcreteKEExtraction.L g N)
          (ConcretePublicModel.statement g N (payloadWidth g N) pub) (.inl true))) := by
  rw [preprocessing, NandArithmetic.Circuit.eval_mapOutput, EncodedOriginalPublicPreprocessing.circuit_eval]
  exact Generic.discardContext_eval _ _ _ _


variable (outer : EncodedOTPrograms.Programs outerRT outerST keyWidth responseWidth)
  (gcIO : ClassicalOracleBackend.Primitive (descriptorWidth g N r k fg) codeWidth)
  {ImageST ImageResponse : Type*} (imageOT : CircuitOT r k fg ImageST ImageResponse)

/-- The executable public algorithm uses only the original OT sender and
classical GC obfuscator, plus explicit fresh fair bits. -/
def primitive : ClassicalOracleBackend.Primitive ((originalPublicWidth g N keyWidth+0)+1)
    (payloadWidth g N*cipherWidth g N r codeWidth responseWidth) :=
  Generic.primitive (EncodedClassicalOriginalPrograms.encryptionImplementation
      (fresh := freshWidth g N r) outer gcIO)
    (publicDescriptionCircuit g N keyWidth 0)
    (preprocessing (N := N) (keyWidth := keyWidth) g)
    (EncodedKEEncryption.Concrete.endpointCircuit
      (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
      g N (payloadWidth g N) imageOT)

theorem encryption_semantics (hcorrect : outer.Correct) :
    ClassicalOracleBackend.semantics
      (EncodedClassicalOriginalPrograms.encryptionImplementation (fresh := freshWidth g N r) outer gcIO) =
      EncodedKEEncryption.primitiveSemantics (freshWidth := freshWidth g N r)
        (outer.toOT hcorrect) gcIO.law := by
  funext op x
  cases op with
  | fairBits => exact EncodedClassicalOriginalPrimitives.fairBits_law _ x
  | gcIO => rfl
  | sender => exact outer.senderClassical_law hcorrect x

attribute [local irreducible] KEWitnessEncoding.witnessLength
  KEStatementEncoding.generatedKappa KESelectorCircuit.gateCapacity
  EncodedKEEncryption.Concrete.endpointCircuit EncodedKEEncryption.encryptionCircuit

/-- Literal equality with the native IND ciphertext law at every runtime
public key and both message bits, including all payload errors. -/
theorem primitive_law [Fintype ImageST] [Nonempty ImageST] [Fintype ImageResponse]
    (hcorrect : outer.Correct)
    (rawDecode : Bits (originalPublicWidth g N keyWidth+0) →
      (Fin (payloadWidth g N) → Bits (cipherWidth g N r codeWidth responseWidth)) → FiniteRealLaw Bool)
    (pub : OriginalPublic g N keyWidth) (d : Bits 0) (b : Bool) :
    (primitive g outer gcIO imageOT).law
      (Fin.append (encodePublicDescription g N keyWidth pub d) (fun _ : Fin 1 => b)) =
    EncodedINDClassical.Honest.ciphertextLaw
      (EncodedOriginalPublicT.experiment g N (outer.toOT hcorrect) imageOT gcIO.law rawDecode (pub,d))
      (EncodedINDClassicalNative.encodeCipher (N := N) (r := r)
        (codeWidth := codeWidth) (responseWidth := responseWidth) g) b := by
  rw [primitive, Generic.primitive_law, encryption_semantics g outer gcIO hcorrect]
  rw [Generic.circuit_eval _ _ _ _ _ _ _ _ _ (preprocessing_eval g pub d),
    publicDescriptionCircuit_law]
  let E := EncodedOriginalPublicT.experiment g N (outer.toOT hcorrect) imageOT gcIO.law rawDecode (pub,d)
  have he (v : Bool) :
      (EncodedKEEncryption.Concrete.endpointCircuit
        (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
        g N (payloadWidth g N) imageOT).eval
        (EncodedKEEncryption.primitiveSemantics (freshWidth := freshWidth g N r) (outer.toOT hcorrect) gcIO.law)
        (EncodedCommonOracle.encryptionInput true (flattenBlocks pub.2)
          (if v then KE.queryKnownInput (Lw := ConcreteKEExtraction.L g N)
              (ConcretePublicModel.statement g N (payloadWidth g N) pub) (.inl true)
            else KE.queryKnownInput (Lw := ConcreteKEExtraction.L g N)
              (ConcretePublicModel.statement g N (payloadWidth g N) pub) (.inl false))) =
        (E.enc v).map EncodedKEEncryption.encodeCiphertext := by
    rw [input_eq]
    cases v <;>
      simpa only [E, EncodedOriginalPublicT.experiment, ConcreteKEExtraction.experiment,
        KE.orientedExperiment, KernelOrientedSampler.fromQueries, Function.comp_def,
        Bool.false_eq_true, Bool.true_eq, ↓reduceIte,
        EncodedCommonOracle.encryptionInput, EncodedKEEncryption.guardedInput,
        EncodedKEEncryption.publicInput, EncodedOriginalPayload.flattenBlocks,
        payloadWidth, EncodedCommonOracle.Original.Resources.payloadLength,
        freshWidth, descriptorWidth, knownWidth,
        EncodedCommonOracle.Original.Resources.knownLength,
        EncodedCommonOracle.Original.Resources.witnessLength,
        ConcreteKEExtraction.arity, KESelectorCircuit.witnessLength,
        ConcreteKEExtraction.layout, ConcreteKEExtraction.L,
        CompiledPublicStatement.witnessLength_eq] using
      EncodedKEEncryption.Concrete.endpointCircuit_exact
        g N (payloadWidth g N) imageOT (outer.toOT hcorrect) gcIO.law pub.2 _
  apply eq_of_expect_eq
  intro test
  change ((E.payload b).bind _).expect test = _
  simp only [EncodedINDClassical.Honest.ciphertextLaw, expect_bind, expect_map]
  apply expect_congr
  intro payload
  simp_rw [he]
  rw [← independent_map]
  simp only [expect_map]
  rfl

end Original

end NuSeal.EquivalentKeyNativeEncryption

#print axioms NuSeal.EquivalentKeyNativeEncryption.Original.primitive
#print axioms NuSeal.EquivalentKeyNativeEncryption.Original.primitive_law
