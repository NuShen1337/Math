import Theoretical.CCA2.Games.NativeCCAWordEncryption
import Theoretical.CCA2.Games.NativeCCARawEncryption
import Theoretical.Recovery.EquivalentKeyNativeEncryptionResources

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section

/-! Specialize the word circuit to the unchanged original native encryptor.
The public description, entire primitive tape, noisy payload, actual GC iO
law and OT sender law are retained exactly in every coordinate.
-/
namespace NuSeal.NativeCCA.WordEncryptionOriginal
open EncodedOracleDAG FiniteRealLaw WrapperResources
open EncodedOriginalPayload hiding Bits
open EncodedOriginalQuantumPrograms
open ClassicalOracleBackend

section Single
variable {N s m : Nat} (hN : 16 ≤ N)
  (g : Compiler.EvaluatorGraph s (SourcePaddingCircuit.originalLength N hN) m)
  {r k fg outerRT outerST keyWidth responseWidth codeWidth : Nat}
  (outer : EncodedOTPrograms.Programs outerRT outerST keyWidth responseWidth)
  (gcIO : Primitive (descriptorWidth g N r k fg) codeWidth)
  {ImageST ImageResponse : Type*} (imageOT : CircuitOT r k fg ImageST ImageResponse)

def program (ell : Nat) := WordEncryption.primitive
  (RawEncryption.encryptionProgram hN g outer gcIO imageOT) ell

theorem program_run (ell : Nat) (pub : OriginalPublic g N keyWidth) (word : Bits ell)
    (tapes : Fin ell → Bits (RawEncryption.encryptionProgram hN g outer gcIO imageOT).coins) :
    (program hN g outer gcIO imageOT ell).run
      (Fin.append (encodePublicDescription g N keyWidth pub (fun i : Fin 0 => Fin.elim0 i)) word)
      (Circuit.flattenBundle tapes) = Circuit.flattenBundle
        (fun i => RawEncryption.rawEncrypt hN g outer gcIO imageOT pub (word i) (tapes i)) := by
  exact WordEncryption.primitive_run _ _ _ _

theorem program_raw_law (ell : Nat) (pub : OriginalPublic g N keyWidth) (word : Bits ell) :
    (program hN g outer gcIO imageOT ell).law
      (Fin.append (encodePublicDescription g N keyWidth pub (fun i : Fin 0 => Fin.elim0 i)) word) =
      (independent (fun i => (uniform (Bits (RawEncryption.encryptionProgram hN g outer gcIO imageOT).coins)).map
        (RawEncryption.rawEncrypt hN g outer gcIO imageOT pub (word i)))).map Circuit.flattenBundle := by
  exact WordEncryption.primitive_law _ _ _

/-- Exact original joint encryption law at the fixed runtime public key;
no success conditioning, ideal inner randomness or supplied law identity. -/
theorem program_original_law [Fintype ImageST] [Nonempty ImageST] [Fintype ImageResponse]
    (hcorrect : outer.Correct) (ell : Nat) (pub : OriginalPublic g N keyWidth) (word : Bits ell) :
    (program hN g outer gcIO imageOT ell).law
      (Fin.append (encodePublicDescription g N keyWidth pub (fun i : Fin 0 => Fin.elim0 i)) word) =
      (independent (fun i => (OriginalOuterCorrectness.encryptionLaw N hN g (outer.toOT hcorrect) imageOT
        (fun code => gcIO.law (GarblingCircuit.description code)) pub (word i)).map
          (EncodedINDClassicalNative.encodeCipher g))).map Circuit.flattenBundle := by
  rw [program_raw_law]
  simp_rw [RawEncryption.raw_encryption_law hN g outer gcIO imageOT hcorrect]

end Single

section Family
variable {s a m r k fg outerRT outerST keyWidth codeWidth responseWidth : Nat → Nat}
  (g : ∀ N, Compiler.EvaluatorGraph (s N) (a N) (m N))
  (outer : ∀ N, EncodedOTPrograms.Programs (outerRT N) (outerST N) (keyWidth N) (responseWidth N))
  (gcIO : ∀ N, Primitive (descriptorWidth (g N) N (r N) (k N) (fg N)) (codeWidth N))
  {ImageST ImageResponse : Nat → Type*}
  (imageOT : ∀ N, CircuitOT (r N) (k N) (fg N) (ImageST N) (ImageResponse N))
  (ell : Nat → Nat)
  (hm : PolynomiallyBounded m) (hr : PolynomiallyBounded r)
  (hk : PolynomiallyBounded k) (hfg : PolynomiallyBounded fg)
  (hkey : PolynomiallyBounded keyWidth) (hcode : PolynomiallyBounded codeWidth)
  (hresponse : PolynomiallyBounded responseWidth) (houterST : PolynomiallyBounded outerST)
  (hsender : PolynomiallyBounded (fun N => (outer N).senderCircuit.gates))
  (hgcIO : PolynomialFamily gcIO) (hell : PolynomiallyBounded ell)

include hm hr hk hfg hkey hcode hresponse houterST hsender hgcIO hell in
/-- Actual word-family resources follow from the already proved original
native bit-family theorem and polynomial word length, not an encryptor price. -/
theorem original_polynomial_word_family : PolynomialFamily (fun N => WordEncryption.primitive
    (EquivalentKeyNativeEncryption.Original.primitive (g N) (outer N) (gcIO N) (imageOT N)) (ell N)) := by
  apply WordEncryption.polynomial_word_family
  · exact EquivalentKeyNativeEncryption.Original.primitive_polynomial
      g outer gcIO imageOT hm hr hk hfg hkey hcode hresponse houterST hsender hgcIO
  · exact hell

end Family
end NuSeal.NativeCCA.WordEncryptionOriginal
