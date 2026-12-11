import Theoretical.Transfer.Encoded.EncodedCommonOracleSampleLaw
import Theoretical.Encryption.Encoded.EncodedOriginalPayloadPublic
import Theoretical.Primitives.EncodedKEEncryptionConcrete

/-! # The exact original common oracle on complete public input

The fixed graph contains the original generated M twice and the actual
conditional KE encryption graph at each coordinate. Public P and descriptor d
are runtime input bits; the fresh decoder primitive reads those bits. The
complete output law is the original commonOracle law for every P, d and input
ciphertext, without a validity, payload-law, correctness or certificate premise.
-/
noncomputable section
namespace NuSeal.EncodedCommonOracle.Original
open EncodedOracleDAG EncodedKEEncryption
open EncodedOriginalPayload hiding Bits
open FiniteRealLaw InnerMatrixScheme
set_option maxHeartbeats 200000
attribute [local irreducible] GarblingCircuit.descriptionLength
  Generated.config Config.payloadLength
  EncodedKEEncryption.signature EncodedCommonOracle.backendSignature EncodedOracleDAG.sumSignature


variable {s a m : Nat} (g : Compiler.EvaluatorGraph s a m) (N : Nat)
  {r k fg keyWidth codeWidth responseWidth : Nat}
  {ImageST ImageResponse : Type*}

local notation "PSize" => OriginalAlgorithms.repeatCount N * Config.payloadLength (Generated.config g N)
local notation "WitnessSize" => ConcreteKEExtraction.L g N
local notation "KnownSize" => KE.knownCount (ConcreteKEExtraction.K g N PSize) WitnessSize
local notation "CipherSize" => ciphertextLength WitnessSize KnownSize r codeWidth responseWidth

/-- The graph is fixed before the public key, description, and challenge arrive. -/
def circuit (menuWidth dWidth : Nat) (imageOT : CircuitOT r k fg ImageST ImageResponse) :
    Circuit (EncodedCommonOracle.signature
      (encryptionSignature WitnessSize KnownSize r k fg (ConcreteKEExtraction.cap g N PSize)
        keyWidth codeWidth responseWidth) PSize menuWidth CipherSize
      (originalPublicWidth g N keyWidth+dWidth)
      (repeatedTapeWidth (Generated.config g N) (OriginalAlgorithms.repeatCount N)))
      (sampleInputs CipherSize (WitnessSize*keyWidth) KnownSize
        (originalPublicWidth g N keyWidth+dWidth)) 1 :=
  sampleCommonOracle (L := PSize) (k := menuWidth) (w := CipherSize)
    (keyBits := WitnessSize*keyWidth) (known := KnownSize)
    (contextWidth := originalPublicWidth g N keyWidth+dWidth)
    (oraclePayloadCircuit g N keyWidth (WitnessSize*keyWidth) KnownSize dWidth)
    (EncodedKEEncryption.Concrete.endpointCircuit
      (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
      g N PSize imageOT)

/-- Canonical ordinary-bit input. The two known-input words are explicit;
constructing them efficiently is discharged by a separate NAND preprocessor. -/
def input {dWidth : Nat} (p : OriginalPublic g N keyWidth) (d : Bits dWidth)
    (challenge : ConcreteKEExtraction.Cipher g N PSize r (Bits codeWidth) (Bits responseWidth)) :=
  encodeSampleInput (encodeCiphertext challenge) (flattenBlocks p.2)
    (KE.queryKnownInput (Lw := WitnessSize) (ConcretePublicModel.statement g N PSize p) (Sum.inl false))
    (KE.queryKnownInput (Lw := WitnessSize) (ConcretePublicModel.statement g N PSize p) (Sum.inl true))
    (encodePublicDescription g N keyWidth p d)

/-- This one interpreter serves every public input; P and d are decoded from
its actual context argument, rather than captured by a public-specific oracle. -/
def runtimeDecode {dWidth : Nat}
    (decode : OriginalPublic g N keyWidth → Bits dWidth →
      (Fin PSize → ConcreteKEExtraction.Cipher g N PSize r (Bits codeWidth) (Bits responseWidth)) →
        FiniteRealLaw Bool)
    (context : Bits (originalPublicWidth g N keyWidth+dWidth))
    (cs : Fin PSize → Bits CipherSize) : FiniteRealLaw Bool :=
  decode (decodeContextPublic g N keyWidth context) (decodeContextDescription g N keyWidth context)
    (fun i => decodeCiphertext (cs i))

variable [Fintype ImageST] [Nonempty ImageST] [Fintype ImageResponse]
  {OuterRT OuterST : Type*} [Fintype OuterST] [Nonempty OuterST]
  (outer : TwoMessageOT OuterRT OuterST (Bits keyWidth) (Bits responseWidth))
  (imageOT : CircuitOT r k fg ImageST ImageResponse)
  (gcIO : Bits (gcWidth (ConcreteKEExtraction.L g N) (KE.knownCount (ConcreteKEExtraction.K g N (OriginalAlgorithms.repeatCount N * Config.payloadLength (Generated.config g N))) (ConcreteKEExtraction.L g N)) r k fg (ConcreteKEExtraction.cap g N (OriginalAlgorithms.repeatCount N * Config.payloadLength (Generated.config g N)))) → FiniteRealLaw (Bits codeWidth))
  {dWidth : Nat}
  (decode : OriginalPublic g N keyWidth → Bits dWidth →
    (Fin (OriginalAlgorithms.repeatCount N * Config.payloadLength (Generated.config g N)) → ConcreteKEExtraction.Cipher g N (OriginalAlgorithms.repeatCount N * Config.payloadLength (Generated.config g N)) r (Bits codeWidth) (Bits responseWidth)) →
      FiniteRealLaw Bool)


/-- One runtime interpreter for all public samples and descriptions. -/
def runtimeSemantics (menuWidth : Nat) :
    Semantics (EncodedCommonOracle.signature
      (encryptionSignature WitnessSize KnownSize r k fg (ConcreteKEExtraction.cap g N PSize)
        keyWidth codeWidth responseWidth) PSize menuWidth CipherSize
      (originalPublicWidth g N keyWidth+dWidth)
      (repeatedTapeWidth (Generated.config g N) (OriginalAlgorithms.repeatCount N))) :=
  (sumSemantics
        (σ := encryptionSignature WitnessSize KnownSize r k fg (ConcreteKEExtraction.cap g N PSize)
          keyWidth codeWidth responseWidth)
        (τ := backendSignature PSize menuWidth CipherSize (originalPublicWidth g N keyWidth+dWidth)
          (repeatedTapeWidth (Generated.config g N) (OriginalAlgorithms.repeatCount N)))
        (primitiveSemantics (freshWidth := freshLength (WitnessSize+KnownSize) r) outer gcIO)
        (backendSemantics (L := PSize) (k := menuWidth) (w := CipherSize)
          (contextWidth := originalPublicWidth g N keyWidth+dWidth)
          (tapeWidth := repeatedTapeWidth (Generated.config g N) (OriginalAlgorithms.repeatCount N))
          (runtimeDecode (r := r) (keyWidth := keyWidth) (codeWidth := codeWidth)
          (responseWidth := responseWidth) (dWidth := dWidth) g N decode)))

set_option backward.isDefEq.respectTransparency false
-- Keep canonical numeric dimensions opaque while allowing their interface aliases to unfold.
attribute [local irreducible] KEWitnessEncoding.witnessLength
  KEStatementEncoding.generatedKappa KESelectorCircuit.gateCapacity

attribute [local irreducible] circuit input runtimeDecode
  EncodedOriginalPayload.oraclePayloadCircuit EncodedKEEncryption.Concrete.endpointCircuit
  EncodedKEEncryption.encryptionCircuit


-- Retain the original section parameters in the public theorem.
set_option linter.unusedSectionVars false in
/-- Exact equality with the existing original experiment, including all bad
keys, all noisy payloads, every padded selector and every decoder outcome. -/
theorem circuit_exact (menuWidth : Nat)
    (p : OriginalPublic g N keyWidth) (d : Bits dWidth)
    (challenge : ConcreteKEExtraction.Cipher g N PSize r (Bits codeWidth) (Bits responseWidth)) :
    (circuit (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
      g N menuWidth dWidth imageOT).eval
      (runtimeSemantics (r := r) (k := k) (fg := fg) (keyWidth := keyWidth)
        (codeWidth := codeWidth) (responseWidth := responseWidth) g N outer gcIO decode menuWidth)
      (input (r := r) (keyWidth := keyWidth) (codeWidth := codeWidth)
        (responseWidth := responseWidth) g N p d challenge) =
      ((ConcreteKEExtraction.experiment g N PSize outer imageOT
        (fun C => gcIO (GarblingCircuit.description C))
        (Generated.repeatedPayload g N (OriginalAlgorithms.repeatCount N)) decode (p,d)).commonOracle
        (2^menuWidth) challenge).map (fun b _ => b) := by
  let E := ConcreteKEExtraction.experiment g N PSize outer imageOT
    (fun C => gcIO (GarblingCircuit.description C))
    (Generated.repeatedPayload g N (OriginalAlgorithms.repeatCount N)) decode (p,d)
  let codec := ciphertextEquiv WitnessSize KnownSize r codeWidth responseWidth
  have h := sampleCommonOracle_exact
    (σ := encryptionSignature WitnessSize KnownSize r k fg (ConcreteKEExtraction.cap g N PSize)
      keyWidth codeWidth responseWidth)
    (L := PSize) (k := menuWidth) (w := CipherSize)
    (keyBits := WitnessSize*keyWidth) (known := KnownSize)
    (contextWidth := originalPublicWidth g N keyWidth+dWidth)
    (tapeWidth := repeatedTapeWidth (Generated.config g N) (OriginalAlgorithms.repeatCount N))
    (primitiveSemantics (freshWidth := freshLength (WitnessSize+KnownSize) r) outer gcIO) (runtimeDecode (r := r) (keyWidth := keyWidth) (codeWidth := codeWidth)
          (responseWidth := responseWidth) (dWidth := dWidth) g N decode)
    (oraclePayloadCircuit g N keyWidth (WitnessSize*keyWidth) KnownSize dWidth)
    (EncodedKEEncryption.Concrete.endpointCircuit
      (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
      g N PSize imageOT)
    (encodedExperiment E codec) (encodeCiphertext challenge) (flattenBlocks p.2)
    (KE.queryKnownInput (Lw := WitnessSize) (ConcretePublicModel.statement g N PSize p) (Sum.inl false))
    (KE.queryKnownInput (Lw := WitnessSize) (ConcretePublicModel.statement g N PSize p) (Sum.inl true))
    (encodePublicDescription g N keyWidth p d)
  have hpayload : ∀ b : Bool,
      samplePayloadLaw
        (oraclePayloadCircuit g N keyWidth (WitnessSize*keyWidth) KnownSize dWidth)
        (Fin.append (flattenBlocks p.2)
          (Fin.append (KE.queryKnownInput (Lw := WitnessSize) (ConcretePublicModel.statement g N PSize p) (Sum.inl false))
            (Fin.append (KE.queryKnownInput (Lw := WitnessSize) (ConcretePublicModel.statement g N PSize p) (Sum.inl true))
              (encodePublicDescription g N keyWidth p d)))) b = (encodedExperiment E codec).payload b := by
    intro b
    exact oraclePayloadCircuit_law g N keyWidth _ _ _ p d b
  have henc : ∀ b : Bool,
      (EncodedKEEncryption.Concrete.endpointCircuit
        (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
        g N PSize imageOT).eval (primitiveSemantics (freshWidth := freshLength (WitnessSize+KnownSize) r) outer gcIO)
        (encryptionInput true (flattenBlocks p.2)
          (if b then KE.queryKnownInput (Lw := WitnessSize) (ConcretePublicModel.statement g N PSize p) (Sum.inl true)
            else KE.queryKnownInput (Lw := WitnessSize) (ConcretePublicModel.statement g N PSize p) (Sum.inl false))) =
        (encodedExperiment E codec).enc b := by
    intro b
    cases b <;> exact EncodedKEEncryption.Concrete.endpointCircuit_exact
      g N PSize imageOT outer gcIO p.2 _
  have hdecode : runtimeDecode (r := r) (keyWidth := keyWidth) (codeWidth := codeWidth)
          (responseWidth := responseWidth) (dWidth := dWidth) g N decode (encodePublicDescription g N keyWidth p d) =
      (encodedExperiment E codec).decode := by
    funext cs
    simp only [runtimeDecode,decodeContextPublic_encode,decodeContextDescription_encode]
    rfl
  have result := h hpayload henc hdecode
  rw [show encodeCiphertext challenge = codec challenge from rfl,
    encodedExperiment_commonOracle] at result
  simpa only [circuit, input, runtimeSemantics, E, codec, ciphertextEquiv, Equiv.coe_fn_mk] using result

end NuSeal.EncodedCommonOracle.Original
