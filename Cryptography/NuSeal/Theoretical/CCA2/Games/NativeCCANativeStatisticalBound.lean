import Theoretical.CCA2.Implementation.NativeCCAActualTagBound
import Theoretical.CCA2.Games.NativeCCANativeCorrectness

/-! Native instantiation of the complete finite statistical CCA reduction.
Both bad-event terms are proved for the original supported honest keys.
The computational term is still the concrete common-simulator seed hit;
global CPA averaging and native attacker/resource/source compilation remain.
-/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace NuSeal.NativeCCA.NativeStatisticalBound
open EncodedOracleDAG FiniteRealLaw
open EncodedOriginalNativeIOBounds EncodedOriginalNativeRoles EncodedOriginalNativeEvaluator
open EncodedOriginalInstantiatedConfiguration EncodedOriginalNativeHonestData
open Interaction InteractionLazy

variable {nativeCodeWidth : Nat → Nat}
  (obfuscate : ClassicalOracleBackend.Family
    (fun lam => 3*UniversalNand.descriptionBits (lam+1) (lam+3)) nativeCodeWidth)
  (hObfuscate : ClassicalOracleBackend.PolynomialFamily obfuscate)
  (evaluator : EvaluatorFamily (IOFamily.standard obfuscate hObfuscate)) (ot : OTFamily)

/-- No statistical game bound, native correctness interface, or encryption-law
identity is a supplied premise. The original Perfect evaluator and OT data
yield correctness; the exact tag-game refinement yields the D*2^-N term. -/
theorem native_finite_cca_bound {State : Type*}
    (hPerfect : evaluator.Perfect) (N : Nat) (hN : 16 ≤ N) :
    let data := originalData obfuscate hObfuscate evaluator ot N hN
    let outer := ot.programs (otRole N)
    let encProgram := RawEncryption.encryptionProgram hN data.graph outer data.gcIO (ot.image (otRole N))
    ∀ sample : OriginalAlgorithms.FullSample N hN data.graph (Bits (ot.receiverTape (otRole N))),
    0 < (OriginalAlgorithms.fullKeyGen N hN data.graph
      (fun code => data.source.law code.serialize.bits)).weight sample →
    let enc := RawEncryption.rawEncrypt hN data.graph outer data.gcIO (ot.image (otRole N))
      (OriginalAlgorithms.publicProjection N hN data.graph (ot.ot (otRole N)).first sample)
    let dec := RawEncryption.rawDecrypt hN data.graph outer data.execute (ot.correct (otRole N)) sample
    ∀ (ell q0 d0 q1 d1 : Nat) (_fallback : Bundle (Fin ell → Bits encProgram.coins) (Word N))
      (star : Word ell)
      (first : Program (Word ell) (Fin ell → Bits encProgram.coins)
        (Fin ell → RawEncryption.RawCipher hN data.graph
          (r := ot.receiverTape (otRole N))
          (codeWidth := nativeCodeWidth ((configuration obfuscate hObfuscate evaluator ot).gcRole N))
          (responseWidth := ot.responseWidth (otRole N))) (Word N) (FirstResult State) q0 d0)
      (second : State → Ciphertext (Fin ell → RawEncryption.RawCipher hN data.graph
          (r := ot.receiverTape (otRole N))
          (codeWidth := nativeCodeWidth ((configuration obfuscate hObfuscate evaluator ot).gcRole N))
          (responseWidth := ot.responseWidth (otRole N))) (Word N) →
        Program (Word ell) (Fin ell → Bits encProgram.coins)
          (Fin ell → RawEncryption.RawCipher hN data.graph
            (r := ot.receiverTape (otRole N))
            (codeWidth := nativeCodeWidth ((configuration obfuscate hObfuscate evaluator ot).gcRole N))
            (responseWidth := ot.responseWidth (otRole N))) (Word N) Bool q1 d1),
    |(GameGap.realProbability (encryptWord enc) (decodeWord dec) star true first second -
      GameGap.realProbability (encryptWord enc) (decodeWord dec) star false first second)/2| ≤
      GameGap.hitProbability (encryptWord enc) star first second +
        ((q0+q1+1 : Nat) : ℝ)*ell*((2 : ℝ)^N)⁻¹ + ((d0+d1 : Nat) : ℝ)*((2 : ℝ)^N)⁻¹ := by
  dsimp only
  intro sample hs ell q0 d0 q1 d1 fallback star first second
  apply ActualTagBound.finite_word_cca_bound _ _ fallback star first second (((2 : ℝ)^N)⁻¹) (by positivity)
  intro bit
  exact (NativeCorrectness.native_raw_bit_error_lt
    obfuscate hObfuscate evaluator ot hPerfect N hN sample hs bit).le

end NuSeal.NativeCCA.NativeStatisticalBound
