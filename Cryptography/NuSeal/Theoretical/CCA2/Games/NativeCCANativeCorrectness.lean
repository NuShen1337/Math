import Theoretical.CCA2.Games.NativeCCARawEncryption
import Theoretical.CCA2.Games.NativeCCAHonestCorrectness

/-! Instantiate the actual query-local CCA correctness bound with the fixed
native iO/OT configuration and its already checked honest-key certificate.
The raw sampler is an existing actual NAND primitive; the full original
KeyGen support, noisy payload and complete primitive tapes are retained.
-/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace NuSeal.NativeCCA.NativeCorrectness
open EncodedOracleDAG FiniteRealLaw
open EncodedOriginalNativeIOBounds EncodedOriginalNativeRoles EncodedOriginalNativeEvaluator
open EncodedOriginalInstantiatedConfiguration EncodedOriginalNativeHonestData
open Interaction InteractionLazy

variable {nativeCodeWidth : Nat → Nat}
  (obfuscate : ClassicalOracleBackend.Family
    (fun lam => 3*UniversalNand.descriptionBits (lam+1) (lam+3)) nativeCodeWidth)
  (hObfuscate : ClassicalOracleBackend.PolynomialFamily obfuscate)
  (evaluator : EvaluatorFamily (IOFamily.standard obfuscate hObfuscate)) (ot : OTFamily)

theorem native_raw_bit_error_lt (hPerfect : evaluator.Perfect) (N : Nat) (hN : 16 ≤ N) :
    let data := originalData obfuscate hObfuscate evaluator ot N hN
    let outer := ot.programs (otRole N)
    let encProgram := RawEncryption.encryptionProgram hN data.graph outer data.gcIO (ot.image (otRole N))
    ∀ sample : OriginalAlgorithms.FullSample N hN data.graph (Bits (ot.receiverTape (otRole N))),
    0 < (OriginalAlgorithms.fullKeyGen N hN data.graph
      (fun code => data.source.law code.serialize.bits)).weight sample → ∀ bit : Bool,
    (uniform (Bits encProgram.coins)).prob (fun tape =>
      RawEncryption.rawDecrypt hN data.graph outer data.execute (ot.correct (otRole N)) sample
        (RawEncryption.rawEncrypt hN data.graph outer data.gcIO (ot.image (otRole N))
          (OriginalAlgorithms.publicProjection N hN data.graph (ot.ot (otRole N)).first sample) bit tape) ≠ some bit) <
      ((2 : ℝ)^N)⁻¹ := by
  dsimp only
  intro sample hs bit
  let data := originalData obfuscate hObfuscate evaluator ot N hN
  have hl := RawEncryption.decoded_raw_law hN data.graph (ot.programs (otRole N)) data.gcIO
    (ot.image (otRole N)) data.execute (ot.correct (otRole N)) sample bit
  have hp := congrArg (fun law : FiniteRealLaw (Option Bool) => law.prob (fun out => out ≠ some bit)) hl
  rw [prob_map,prob_map] at hp
  have hn := EncodedOriginalNativeReliability.honestKey_error_lt
    obfuscate hObfuscate evaluator ot hPerfect N hN sample hs bit
  exact hp.trans_lt hn

/-- The desired native coefficient, now with the bit-error premise discharged
by the actual native full-tape sampler and the existing Perfect evaluator.
No additional correctness, ciphertext-law or decoder-equivalence hypothesis
appears in this theorem. -/
theorem native_monitor_correctness {Tag State : Type*}
    [Fintype Tag] [DecidableEq Tag] [Nonempty Tag]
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
    ∀ (ell q0 d0 q1 d1 : Nat) (_fallback : Bundle (Fin ell → Bits encProgram.coins) Tag)
      (star : Word ell) (branch : Bool)
      (first : Program (Word ell) (Fin ell → Bits encProgram.coins)
        (Fin ell → RawEncryption.RawCipher hN data.graph
          (r := ot.receiverTape (otRole N))
          (codeWidth := nativeCodeWidth ((configuration obfuscate hObfuscate evaluator ot).gcRole N))
          (responseWidth := ot.responseWidth (otRole N))) Tag (FirstResult State) q0 d0)
      (second : State → Ciphertext (Fin ell → RawEncryption.RawCipher hN data.graph
          (r := ot.receiverTape (otRole N))
          (codeWidth := nativeCodeWidth ((configuration obfuscate hObfuscate evaluator ot).gcRole N))
          (responseWidth := ot.responseWidth (otRole N))) Tag →
        Program (Word ell) (Fin ell → Bits encProgram.coins)
          (Fin ell → RawEncryption.RawCipher hN data.graph
            (r := ot.receiverTape (otRole N))
            (codeWidth := nativeCodeWidth ((configuration obfuscate hObfuscate evaluator ot).gcRole N))
            (responseWidth := ot.responseWidth (otRole N))) Tag Bool q1 d1),
    (uniform (Word ell → Bundle (Fin ell → Bits encProgram.coins) Tag)).prob (fun full =>
      (monitorCCA (encryptWord enc) (decodeWord dec) (oracles full) star branch first second).2.correctness = true) ≤
      ((q0+q1+1 : Nat) : ℝ) * ell * ((2 : ℝ)^N)⁻¹ := by
  dsimp only
  intro sample hs ell q0 d0 q1 d1 fallback star branch first second
  apply HonestCorrectness.word_monitor_probability_le _ _ fallback star branch first second
    (((2 : ℝ)^N)⁻¹) (by positivity)
  intro bit
  exact (native_raw_bit_error_lt obfuscate hObfuscate evaluator ot hPerfect N hN sample hs bit).le

end NuSeal.NativeCCA.NativeCorrectness
