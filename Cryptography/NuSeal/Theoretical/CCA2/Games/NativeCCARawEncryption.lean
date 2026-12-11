import Theoretical.Recovery.EquivalentKeyNativeEncryption
import Theoretical.CCA2.Games.NativeCCAReliability

/-! Complete raw-tape and ciphertext-codec bridge for the actual original
public encryption primitive. No encryption-law or decoding-equivalence field
is assumed: the existing primitive law and total ciphertext codec prove it.
-/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace NuSeal.NativeCCA.RawEncryption
open EncodedOracleDAG FiniteRealLaw
open EncodedOriginalPayload hiding Bits
open EncodedOriginalQuantumPrograms

variable {N s m : Nat} (hN : 16 ≤ N)
  (g : Compiler.EvaluatorGraph s (SourcePaddingCircuit.originalLength N hN) m)
  {r k fg outerRT outerST keyWidth responseWidth codeWidth : Nat}

abbrev RawCipher := Bits (payloadWidth g N*cipherWidth g N r codeWidth responseWidth)
abbrev TypedCipher := OrientedSampler.Ciphertext (payloadWidth g N)
  (EncodedINDClassicalNative.Cipher (N := N) (r := r) (codeWidth := codeWidth)
    (responseWidth := responseWidth) g)

def decodeCipher (raw : RawCipher hN g (r := r) (codeWidth := codeWidth) (responseWidth := responseWidth)) :
    TypedCipher hN g (r := r) (codeWidth := codeWidth) (responseWidth := responseWidth) :=
  fun i => EncodedKEEncryption.decodeCiphertext (fun j => raw (finProdFinEquiv (i,j)))

theorem decode_encode (cipher : TypedCipher hN g (r := r) (codeWidth := codeWidth)
    (responseWidth := responseWidth)) :
    decodeCipher hN g (EncodedINDClassicalNative.encodeCipher g cipher) = cipher := by
  funext i
  simp only [decodeCipher,EncodedINDClassicalNative.encodeCipher,Circuit.flattenBundle_apply,
    EncodedKEEncryption.decode_encode_ciphertext]

theorem encode_decode (raw : RawCipher hN g (r := r) (codeWidth := codeWidth) (responseWidth := responseWidth)) :
    EncodedINDClassicalNative.encodeCipher g (decodeCipher hN g raw) = raw := by
  funext i
  obtain ⟨⟨row,bit⟩,rfl⟩ := finProdFinEquiv.surjective i
  simp only [EncodedINDClassicalNative.encodeCipher,Circuit.flattenBundle_apply,decodeCipher,
    EncodedKEEncryption.encode_decode_ciphertext]

variable (outer : EncodedOTPrograms.Programs outerRT outerST keyWidth responseWidth)
  (gcIO : ClassicalOracleBackend.Primitive (descriptorWidth g N r k fg) codeWidth)
  {ImageST ImageResponse : Type*} (imageOT : CircuitOT r k fg ImageST ImageResponse)

def encryptionProgram := EquivalentKeyNativeEncryption.Original.primitive g outer gcIO imageOT

def rawEncrypt (pub : OriginalPublic g N keyWidth) (b : Bool)
    (tape : Bits (encryptionProgram hN g outer gcIO imageOT).coins) :
    RawCipher hN g (r := r) (codeWidth := codeWidth) (responseWidth := responseWidth) :=
  (encryptionProgram hN g outer gcIO imageOT).run
    (Fin.append (encodePublicDescription g N keyWidth pub (fun i : Fin 0 => Fin.elim0 i))
      (fun _ : Fin 1 => b)) tape

/-- The complete native public algorithm's uniform raw tape, including every
subroutine's reserved randomness, has exactly the serialized original law. -/
theorem raw_encryption_law [Fintype ImageST] [Nonempty ImageST] [Fintype ImageResponse]
    (hcorrect : outer.Correct) (pub : OriginalPublic g N keyWidth) (b : Bool) :
    (uniform (Bits (encryptionProgram hN g outer gcIO imageOT).coins)).map
      (rawEncrypt hN g outer gcIO imageOT pub b) =
    (OriginalOuterCorrectness.encryptionLaw N hN g (outer.toOT hcorrect) imageOT
      (fun code => gcIO.law (GarblingCircuit.description code)) pub b).map
        (EncodedINDClassicalNative.encodeCipher g) := by
  have h := EquivalentKeyNativeEncryption.Original.primitive_law g outer gcIO imageOT hcorrect
    (fun _ _ => pure false) pub (fun i : Fin 0 => Fin.elim0 i) b
  exact h

variable (execute : Bits codeWidth → GarblingCircuit.Raw
  (ConcreteKEExtraction.arity g N (payloadWidth g N)) r → Option (Option Bool))

def rawDecrypt (hcorrect : outer.Correct)
    (sample : OriginalAlgorithms.FullSample N hN g (Bits outerRT))
    (cipher : RawCipher hN g (r := r) (codeWidth := codeWidth) (responseWidth := responseWidth)) : Option Bool :=
  OriginalOuterCorrectness.honestDecrypt N hN g (outer.toOT hcorrect) execute sample
    (decodeCipher hN g cipher)

/-- The original secret is used only by the honest decoder; rawEncrypt still
receives only the serialized public key, message and complete fair tape. -/
theorem decoded_raw_law [Fintype ImageST] [Nonempty ImageST] [Fintype ImageResponse]
    (hcorrect : outer.Correct) (sample : OriginalAlgorithms.FullSample N hN g (Bits outerRT)) (b : Bool) :
    (uniform (Bits (encryptionProgram hN g outer gcIO imageOT).coins)).map
      (fun tape => rawDecrypt hN g outer execute hcorrect sample
        (rawEncrypt hN g outer gcIO imageOT
          (OriginalAlgorithms.publicProjection N hN g (outer.toOT hcorrect).first sample) b tape)) =
    (OriginalOuterCorrectness.encryptionLaw N hN g (outer.toOT hcorrect) imageOT
      (fun code => gcIO.law (GarblingCircuit.description code))
      (OriginalAlgorithms.publicProjection N hN g (outer.toOT hcorrect).first sample) b).map
        (OriginalOuterCorrectness.honestDecrypt N hN g (outer.toOT hcorrect) execute sample) := by
  apply eq_of_expect_eq
  intro test
  have h := congrArg (fun law : FiniteRealLaw (RawCipher hN g (r := r)
      (codeWidth := codeWidth) (responseWidth := responseWidth)) =>
    law.expect (fun raw => test (rawDecrypt hN g outer execute hcorrect sample raw)))
    (raw_encryption_law hN g outer gcIO imageOT hcorrect
      (OriginalAlgorithms.publicProjection N hN g (outer.toOT hcorrect).first sample) b)
  simp only [expect_map] at h ⊢
  simpa only [rawDecrypt,decode_encode] using h

end NuSeal.NativeCCA.RawEncryption
