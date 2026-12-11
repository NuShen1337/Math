import Theoretical.CCA2.Games.NativeCCAGlobalReduction

/-! Full-KeyGen native instantiation of the global finite ROM reduction.
The public sampler and decoded raw law are the checked actual native ones.
Only the original native Perfect/OT correctness data discharge reliability.
The terminal response is a constructed finite ciphertext-only kernel; its
polynomial NAND realization and checked-source connection remain separate.
-/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace NuSeal.NativeCCA.NativeGlobal
open EncodedOracleDAG FiniteRealLaw
open EncodedOriginalPayload hiding Bits
open EncodedOriginalNativeIOBounds EncodedOriginalNativeRoles EncodedOriginalNativeEvaluator
open EncodedOriginalInstantiatedConfiguration EncodedOriginalNativeHonestData
open Interaction InteractionLazy

variable {nativeCodeWidth : Nat → Nat}
  (obfuscate : ClassicalOracleBackend.Family
    (fun lam => 3*UniversalNand.descriptionBits (lam+1) (lam+3)) nativeCodeWidth)
  (hObfuscate : ClassicalOracleBackend.PolynomialFamily obfuscate)
  (evaluator : EvaluatorFamily (IOFamily.standard obfuscate hObfuscate)) (ot : OTFamily)

/-- One j for the whole averaged experiment at N, chosen before any key,
seed or attack-tape sample. No CCA simulation or native law identity is a
hypothesis. The complete original KeyGen is retained without conditioning. -/
theorem native_global_cca_to_bit {Context State : Type*} [Fintype Context]
    (hPerfect : evaluator.Perfect) (N : Nat) (hN : 16 ≤ N) (ell : Nat) [NeZero ell] :
    let data := originalData obfuscate hObfuscate evaluator ot N hN
    let outer := ot.programs (otRole N)
    let encProgram := RawEncryption.encryptionProgram hN data.graph outer data.gcIO (ot.image (otRole N))
    let PK := OriginalPublic data.graph N (ot.keyWidth (otRole N))
    let Coin := Bits encProgram.coins
    let Core := RawEncryption.RawCipher hN data.graph (r := ot.receiverTape (otRole N))
      (codeWidth := nativeCodeWidth ((configuration obfuscate hObfuscate evaluator ot).gcRole N))
      (responseWidth := ot.responseWidth (otRole N))
    let keys := OriginalAlgorithms.fullKeyGen N hN data.graph
      (OuterRT := Bits (ot.receiverTape (otRole N))) (fun code => data.source.law code.serialize.bits)
    let pub := OriginalAlgorithms.publicProjection N hN data.graph (ot.ot (otRole N)).first
    let enc := RawEncryption.rawEncrypt hN data.graph outer data.gcIO (ot.image (otRole N))
    let dec := RawEncryption.rawDecrypt hN data.graph outer data.execute (ot.correct (otRole N))
    ∀ (context : FiniteRealLaw Context) (q0 d0 q1 d1 : Nat)
      (fallback : Bundle (Fin ell → Coin) (Word N))
      (first : GlobalReduction.First PK Coin Core Context State ell N q0 d0)
      (second : GlobalReduction.Second PK Coin Core Context State ell N q1 d1),
    let collect := GlobalReduction.collect context enc fallback first second
    ∃ j : Fin ell,
    |(GlobalReduction.realMean keys context pub enc dec first second true -
      GlobalReduction.realMean keys context pub enc dec first second false)/2| ≤
      2*ell*|signedAdvantage
        (ListHybrid.fixedBitLaw (keys.map pub) (uniform Coin) enc collect j false)
        (ListHybrid.fixedBitLaw (keys.map pub) (uniform Coin) enc collect j true) id| +
      ((q0+q1 : Nat) : ℝ)/(2:ℝ)^ell + ((q0+q1+1 : Nat) : ℝ)*ell*((2:ℝ)^N)⁻¹ +
        ((d0+d1 : Nat) : ℝ)*((2:ℝ)^N)⁻¹ := by
  dsimp only
  intro context q0 d0 q1 d1 fallback first second
  apply GlobalReduction.global_finite_cca_to_bit _ context _ _ _ fallback first second
    (((2:ℝ)^N)⁻¹) (by positivity)
  intro sample hs bit
  exact (NativeCorrectness.native_raw_bit_error_lt
    obfuscate hObfuscate evaluator ot hPerfect N hN sample hs bit).le

end NuSeal.NativeCCA.NativeGlobal
