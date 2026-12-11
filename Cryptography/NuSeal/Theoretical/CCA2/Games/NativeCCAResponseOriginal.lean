import Theoretical.CCA2.Games.NativeCCAResponseGame
import Theoretical.CCA2.Games.NativeCCANativeGlobal
import Theoretical.CCA2.Games.NativeCCAWordEncryptionOriginal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section

/-! Actual fixed-coordinate NAND response under the unchanged original
full KeyGen and complete native encryption tape. Original functionality and
OT correctness discharge the bit error; no CCA or response-law field remains.
The computational checked-source composition is a further theorem.
-/
namespace NuSeal.NativeCCA.ResponseOriginal
open EncodedOracleDAG FiniteRealLaw
open EncodedOriginalPayload hiding Bits
open EncodedOriginalNativeIOBounds EncodedOriginalNativeRoles EncodedOriginalNativeEvaluator
open EncodedOriginalInstantiatedConfiguration EncodedOriginalNativeHonestData

variable {nativeCodeWidth : Nat → Nat}
  (obfuscate : ClassicalOracleBackend.Family
    (fun lam => 3*UniversalNand.descriptionBits (lam+1) (lam+3)) nativeCodeWidth)
  (hObfuscate : ClassicalOracleBackend.PolynomialFamily obfuscate)
  (evaluator : EvaluatorFamily (IOFamily.standard obfuscate hObfuscate)) (ot : OTFamily)

theorem native_cca_to_actual_bit (hPerfect : evaluator.Perfect) (N : Nat) (hN : 16 ≤ N)
    (ell : Nat) [NeZero ell] (a s : Nat) :
    let data := originalData obfuscate hObfuscate evaluator ot N hN
    let outer := ot.programs (otRole N)
    let base := RawEncryption.encryptionProgram hN data.graph outer data.gcIO (ot.image (otRole N))
    let p := originalPublicWidth data.graph N (ot.keyWidth (otRole N))+0
    let keys := OriginalAlgorithms.fullKeyGen N hN data.graph
      (OuterRT := Bits (ot.receiverTape (otRole N))) (fun code => data.source.law code.serialize.bits)
    let publicKey := fun sample => encodePublicDescription data.graph N (ot.keyWidth (otRole N))
      (OriginalAlgorithms.publicProjection N hN data.graph (ot.ot (otRole N)).first sample) (fun i : Fin 0 => Fin.elim0 i)
    let dec := RawEncryption.rawDecrypt hN data.graph outer data.execute (ot.correct (otRole N))
    ∀ (source0 : SamplingTwoStage.First base ell N (p+a) s)
      (source1 : SamplingTwoStage.Second base ell N (p+a) s),
    ∃ j : Fin ell,
    |(GlobalReduction.realMean keys (uniform (Bits a)) publicKey (ResponseAlignment.bitEnc base) dec
        (ResponseGame.first base source0) (ResponseGame.second base source1) true -
      GlobalReduction.realMean keys (uniform (Bits a)) publicKey (ResponseAlignment.bitEnc base) dec
        (ResponseGame.first base source0) (ResponseGame.second base source1) false)/2| ≤
      2*ell*|signedAdvantage (ResponseGame.bitLaw base source0 source1 (keys.map publicKey) j false)
        (ResponseGame.bitLaw base source0 source1 (keys.map publicKey) j true) id| +
      ((Frontend.publicCalls source0.program+Frontend.publicCalls source1.program : Nat) : ℝ)/(2:ℝ)^ell +
      ((Frontend.publicCalls source0.program+Frontend.publicCalls source1.program+1 : Nat) : ℝ)*ell*((2:ℝ)^N)⁻¹ +
      ((Frontend.decryptCalls source0.program+Frontend.decryptCalls source1.program : Nat) : ℝ)*((2:ℝ)^N)⁻¹ := by
  dsimp only
  intro source0 source1
  apply ResponseGame.cca_to_actual_bit _ source0 source1 _ _ _
    ((fun _ _ => false),(fun _ => false),false,(fun _ _ => false)) (((2:ℝ)^N)⁻¹) (by positivity)
  intro sample hs bit
  exact (NativeCorrectness.native_raw_bit_error_lt obfuscate hObfuscate evaluator ot hPerfect N hN sample hs bit).le

end NuSeal.NativeCCA.ResponseOriginal
