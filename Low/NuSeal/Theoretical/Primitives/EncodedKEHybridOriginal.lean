import Theoretical.Primitives.EncodedKEHybridLiteral
import Theoretical.Transfer.Encoded.EncodedCommonOracleOriginalRaw
import Theoretical.Encryption.Encoded.EncodedOriginalPublicPreprocessingResources

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! Original common test for the KE primitive hybrids. All fixed P,d data is
charged literal advice; actual Comp builds its statement before the runtime
ciphertext enters the unchanged common oracle. No context is captured by the
fresh primitive's semantics. -/
noncomputable section
namespace NuSeal.EncodedKEHybrid.Original
open EncodedOracleDAG EncodedKEEncryption FiniteRealLaw InnerMatrixScheme
open EncodedOriginalPayload hiding Bits

variable {s a m : Nat} (g : Compiler.EvaluatorGraph s a m) (N : Nat)
  {r k fg keyWidth codeWidth responseWidth dWidth : Nat}
  {ImageST ImageResponse : Type*}

local notation "PSize" => OriginalAlgorithms.repeatCount N * Config.payloadLength (Generated.config g N)
local notation "Lw" => ConcreteKEExtraction.L g N
local notation "KnownSize" => KE.knownCount (ConcreteKEExtraction.K g N PSize) Lw
local notation "CipherSize" => ciphertextLength Lw KnownSize r codeWidth responseWidth

def contextCircuit (_imageOT : CircuitOT r k fg ImageST ImageResponse)
    (p : OriginalPublic g N keyWidth) (d : Bits dWidth) :=
  ((advice (σ := EncodedCommonOracle.signature
      (encryptionSignature Lw KnownSize r k fg (ConcreteKEExtraction.cap g N PSize)
        keyWidth codeWidth responseWidth) PSize (Nat.clog 2 PSize) CipherSize
      (originalPublicWidth g N keyWidth+dWidth)
      (repeatedTapeWidth (Generated.config g N) (OriginalAlgorithms.repeatCount N)))
      CipherSize (encodePublicDescription g N keyWidth p d)).comp
    (Circuit.ofNand (EncodedOriginalPublicPreprocessing.circuit g N PSize keyWidth dWidth)))

def circuit (imageOT : CircuitOT r k fg ImageST ImageResponse)
    (p : OriginalPublic g N keyWidth) (d : Bits dWidth) :=
  (contextCircuit (codeWidth := codeWidth) (responseWidth := responseWidth) g N imageOT p d).keepInput.comp
    (EncodedCommonOracle.Original.circuit (keyWidth := keyWidth) (codeWidth := codeWidth)
      (responseWidth := responseWidth) g N (Nat.clog 2 PSize) dWidth imageOT)

theorem contextCircuit_eval (imageOT : CircuitOT r k fg ImageST ImageResponse)
    (sem : Semantics (EncodedCommonOracle.signature
      (encryptionSignature Lw KnownSize r k fg (ConcreteKEExtraction.cap g N PSize)
        keyWidth codeWidth responseWidth) PSize (Nat.clog 2 PSize) CipherSize
      (originalPublicWidth g N keyWidth+dWidth)
      (repeatedTapeWidth (Generated.config g N) (OriginalAlgorithms.repeatCount N))))
    (p : OriginalPublic g N keyWidth) (d : Bits dWidth) (challenge : Bits CipherSize) :
    (contextCircuit (codeWidth := codeWidth) (responseWidth := responseWidth) g N imageOT p d).eval sem challenge =
      pure (EncodedOriginalPublicPreprocessing.encodeExtras g N PSize keyWidth dWidth p d) := by
  rw [contextCircuit,Circuit.eval_comp,advice_eval,FiniteRealLaw.pure_bind,
    Circuit.eval_ofNand,EncodedOriginalPublicPreprocessing.circuit_eval]

variable [Fintype ImageST] [Nonempty ImageST] [Fintype ImageResponse]
  {OuterRT OuterST : Type*} [Fintype OuterST] [Nonempty OuterST]
  (outer : TwoMessageOT OuterRT OuterST (Bits keyWidth) (Bits responseWidth))
  (imageOT : CircuitOT r k fg ImageST ImageResponse)
  (gcIO : Bits (gcWidth (ConcreteKEExtraction.L g N)
    (KE.knownCount (ConcreteKEExtraction.K g N
      (OriginalAlgorithms.repeatCount N * Config.payloadLength (Generated.config g N)))
      (ConcreteKEExtraction.L g N)) r k fg
    (ConcreteKEExtraction.cap g N
      (OriginalAlgorithms.repeatCount N * Config.payloadLength (Generated.config g N)))) →
    FiniteRealLaw (Bits codeWidth))
  (rawDecode : Bits (originalPublicWidth g N keyWidth+dWidth) →
    (Fin (OriginalAlgorithms.repeatCount N * Config.payloadLength (Generated.config g N)) →
      Bits (ciphertextLength (ConcreteKEExtraction.L g N)
        (KE.knownCount (ConcreteKEExtraction.K g N
          (OriginalAlgorithms.repeatCount N * Config.payloadLength (Generated.config g N)))
          (ConcreteKEExtraction.L g N)) r codeWidth responseWidth)) → FiniteRealLaw Bool)

/-- Every raw ciphertext word has the original law, since its codec is total
and bijective. P,d are introduced by actual constants and actual preprocessing. -/
theorem circuit_raw_law (p : OriginalPublic g N keyWidth) (d : Bits dWidth)
    (challenge : Bits CipherSize) :
    (circuit (codeWidth := codeWidth) (responseWidth := responseWidth) g N imageOT p d).eval
      (EncodedCommonOracle.Original.rawRuntimeSemantics (r := r) (k := k) (fg := fg)
        (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
        g N outer gcIO rawDecode (Nat.clog 2 PSize)) challenge =
      ((ConcreteKEExtraction.experiment g N PSize outer imageOT
        (fun C => gcIO (GarblingCircuit.description C))
        (Generated.repeatedPayload g N (OriginalAlgorithms.repeatCount N))
        (EncodedCommonOracle.Original.typedDecodeFromRaw (r := r) (keyWidth := keyWidth)
          (codeWidth := codeWidth) (responseWidth := responseWidth) g N rawDecode) (p,d)).commonOracle
          (nextPowerOfTwo PSize) (decodeCiphertext challenge)).map (fun b _ => b) := by
  rw [circuit,Circuit.eval_comp,Circuit.eval_keepInput,contextCircuit_eval,
    law_map_pure,FiniteRealLaw.pure_bind]
  have h := EncodedCommonOracle.Original.rawCircuit_exact g N outer imageOT gcIO rawDecode
    (Nat.clog 2 PSize) p d (decodeCiphertext challenge)
  simpa only [EncodedCommonOracle.Original.input,EncodedCommonOracle.encodeSampleInput,
    encode_decode_ciphertext,EncodedOriginalPublicPreprocessing.encodeExtras,nextPowerOfTwo] using h

theorem circuit_encoded_law (p : OriginalPublic g N keyWidth) (d : Bits dWidth)
    (challenge : ConcreteKEExtraction.Cipher g N PSize r (Bits codeWidth) (Bits responseWidth)) :
    ((circuit (codeWidth := codeWidth) (responseWidth := responseWidth) g N imageOT p d).eval
      (EncodedCommonOracle.Original.rawRuntimeSemantics (r := r) (k := k) (fg := fg)
        (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
        g N outer gcIO rawDecode (Nat.clog 2 PSize)) (encodeCiphertext challenge)).map (fun y => y 0) =
      (ConcreteKEExtraction.experiment g N PSize outer imageOT
        (fun C => gcIO (GarblingCircuit.description C))
        (Generated.repeatedPayload g N (OriginalAlgorithms.repeatCount N))
        (EncodedCommonOracle.Original.typedDecodeFromRaw (r := r) (keyWidth := keyWidth)
          (codeWidth := codeWidth) (responseWidth := responseWidth) g N rawDecode) (p,d)).commonOracle
          (nextPowerOfTwo PSize) challenge := by
  rw [circuit_raw_law,decode_encode_ciphertext]
  apply eq_of_expect_eq
  intro f
  simp only [expect_map]

end NuSeal.EncodedKEHybrid.Original
