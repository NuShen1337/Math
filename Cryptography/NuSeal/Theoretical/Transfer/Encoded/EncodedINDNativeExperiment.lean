import Theoretical.Transfer.Encoded.EncodedINDAsymptotic
import Theoretical.Encryption.Encoded.EncodedOriginalInstantiatedMain

/-! Literal native encryption/decoder connection for T3. Ciphertexts retain
the actual repeated noisy payload and every honest outer encryption. The
fresh two-stage program receives the original raw public/cipher bits. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
noncomputable section
namespace NuSeal.EncodedINDNative
open EncodedOracleDAG FiniteRealLaw EncodedOriginalQuantumPrograms
open EncodedOriginalPayload hiding Bits
open EncodedINDTwoStage

variable {s a m N r k fg outerRT outerST keyWidth codeWidth responseWidth : Nat}
  (g : Compiler.EvaluatorGraph s a m)

abbrev Cipher := ConcreteKEExtraction.Cipher g N (payloadWidth g N) r
  (Bits codeWidth) (Bits responseWidth)

/-- Row-major serialization of the complete original ciphertext vector. -/
def encodeCipher (cipher : OrientedSampler.Ciphertext (payloadWidth g N)
    (Cipher (N := N) (r := r) (codeWidth := codeWidth) (responseWidth := responseWidth) g)) :
    Bits (payloadWidth g N*cipherWidth g N r codeWidth responseWidth) :=
  Circuit.flattenBundle (fun i => EncodedKEEncryption.encodeCiphertext (cipher i))

def encodePublic (context : OriginalPublic g N keyWidth × Bits 0) :
    Bits (originalPublicWidth g N keyWidth+0) :=
  EncodedOriginalPayload.encodePublicDescription g N keyWidth context.1 context.2

/-- Only the fresh evaluator is replaced; all honest native algorithm fields
and the once-only preparation program are literally unchanged. -/
def withIND (p : EncodedOriginalClassicalCrypto.Programs g N r k fg outerRT outerST
    keyWidth codeWidth responseWidth 0)
    (A : Adversary (originalPublicWidth g N keyWidth+0)
      (payloadWidth g N*cipherWidth g N r codeWidth responseWidth)) (flip : Bool) :
    EncodedOriginalClassicalCrypto.Programs g N r k fg outerRT outerST
      keyWidth codeWidth responseWidth 0 := { p with fresh := A.orientedFresh flip }

variable (p : EncodedOriginalClassicalCrypto.Programs g N r k fg outerRT outerST
    keyWidth codeWidth responseWidth 0)
  (A : Adversary (originalPublicWidth g N keyWidth+0)
    (payloadWidth g N*cipherWidth g N r codeWidth responseWidth))
  {ImageST ImageResponse : Type*}
  [fintypeImageST : Fintype ImageST] [nonemptyImageST : Nonempty ImageST] [fintypeImageResponse : Fintype ImageResponse]
  (imageOT : CircuitOT r k fg ImageST ImageResponse) (hcorrect : p.outer.Correct)

omit fintypeImageST nonemptyImageST fintypeImageResponse in
/-- Equality of actual experiment records, including their full honest
encryption laws. There is no assumed honest-law or decoder identity. -/
theorem experiment_withIND
    [Fintype ImageST] [Nonempty ImageST] [Fintype ImageResponse] (flip : Bool) (context : OriginalPublic g N keyWidth × Bits 0) :
    EncodedOriginalPublicT.experiment g N (p.outer.toOT hcorrect) imageOT p.toQuantum.gcIO.law
      (withIND g p A flip).toQuantum.rawDecode context =
    Honest.freshExperiment
      (EncodedOriginalPublicT.experiment g N (p.outer.toOT hcorrect) imageOT p.toQuantum.gcIO.law
        p.toQuantum.rawDecode context)
      (encodeCipher (N := N) (r := r) (codeWidth := codeWidth) (responseWidth := responseWidth) g)
      A flip (encodePublic (N := N) (keyWidth := keyWidth) g context) := by
  rfl

/-- The signed decoder advantage is the actual two-stage IND gap, including
the complete first-stage/quantum-continuation/ciphertext trace law. -/
theorem signedAdvantage_withIND (flip : Bool) (context : OriginalPublic g N keyWidth × Bits 0) :
    let E := EncodedOriginalPublicT.experiment g N (p.outer.toOT hcorrect) imageOT p.toQuantum.gcIO.law
      (withIND g p A flip).toQuantum.rawDecode context
    let base := EncodedOriginalPublicT.experiment g N (p.outer.toOT hcorrect) imageOT p.toQuantum.gcIO.law
      p.toQuantum.rawDecode context
    signedAdvantage (E.honestLaw false) (E.honestLaw true) id =
      if flip then -signedAdvantage
        (A.indLaw (encodePublic (N := N) (keyWidth := keyWidth) g context)
          (Honest.ciphertextLaw base (encodeCipher (N := N) (r := r)
            (codeWidth := codeWidth) (responseWidth := responseWidth) g)) false)
        (A.indLaw (encodePublic (N := N) (keyWidth := keyWidth) g context)
          (Honest.ciphertextLaw base (encodeCipher (N := N) (r := r)
            (codeWidth := codeWidth) (responseWidth := responseWidth) g)) true) id
      else signedAdvantage
        (A.indLaw (encodePublic (N := N) (keyWidth := keyWidth) g context)
          (Honest.ciphertextLaw base (encodeCipher (N := N) (r := r)
            (codeWidth := codeWidth) (responseWidth := responseWidth) g)) false)
        (A.indLaw (encodePublic (N := N) (keyWidth := keyWidth) g context)
          (Honest.ciphertextLaw base (encodeCipher (N := N) (r := r)
            (codeWidth := codeWidth) (responseWidth := responseWidth) g)) true) id := by
  dsimp only
  rw [experiment_withIND]
  exact Honest.signedAdvantage_eq _ _ A flip _

end NuSeal.EncodedINDNative

#print axioms NuSeal.EncodedINDNative.Cipher
#print axioms NuSeal.EncodedINDNative.encodeCipher
#print axioms NuSeal.EncodedINDNative.encodePublic
#print axioms NuSeal.EncodedINDNative.withIND
#print axioms NuSeal.EncodedINDNative.experiment_withIND
#print axioms NuSeal.EncodedINDNative.signedAdvantage_withIND
