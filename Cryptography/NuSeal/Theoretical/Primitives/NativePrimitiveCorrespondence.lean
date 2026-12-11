import Theoretical.Primitives.NativeOTRealization
import Theoretical.Transfer.NativeIORefinement
import Theoretical.Transfer.Classical.ConstructedClassicalIND
import Theoretical.Transfer.Quantum.ConstructedQuantumIND

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-! # End-to-end native IND from reference primitive games

These roots consume reference-game security and explicit law refinement,
not native security predicates at the constructed roles. Algorithm resources,
perfect evaluator functionality and the adversary model stay visible.
-/
namespace NuSeal.NativePrimitiveCorrespondence
open EncodedOracleDAG WrapperResources
open EncodedOriginalNativeRoles EncodedOriginalNativeIOBounds EncodedOriginalNativeEvaluator
open EncodedOriginalInstantiatedConfiguration

structure ClassicalPremises (io : IOFamily) (ot : OTFamily) where
  otReference : NativeOTRefinement.ReferenceLaws ot
  ioReference : NativeIORefinement.ReferenceLaw io
  receiverError : Nat → ℝ
  senderError : Nat → ℝ
  senderPrivacyError : Nat → ℝ
  ioError : Nat → ℝ
  otRefines : NativeOTRefinement.Refines ot otReference receiverError senderError
  ioRefines : NativeIORefinement.Refines io ioReference ioError
  receiverSecure : NativeOTRefinement.ReceiverSecureClassical otReference
  senderPrivate : NativeOTRefinement.StatisticalSender otReference senderPrivacyError
  ioSecure : NativeIORefinement.SecureClassical ioReference
  receiverError_negligible : Negligible receiverError
  senderError_negligible : Negligible senderError
  senderPrivacyError_negligible : Negligible senderPrivacyError
  ioError_negligible : Negligible ioError

structure QuantumPremises (io : IOFamily) (ot : OTFamily) where
  otReference : NativeOTRefinement.ReferenceLaws ot
  ioReference : NativeIORefinement.ReferenceLaw io
  receiverError : Nat → ℝ
  senderError : Nat → ℝ
  senderPrivacyError : Nat → ℝ
  ioError : Nat → ℝ
  otRefines : NativeOTRefinement.Refines ot otReference receiverError senderError
  ioRefines : NativeIORefinement.Refines io ioReference ioError
  receiverSecure : NativeOTRefinement.ReceiverSecureQuantum otReference
  senderPrivate : NativeOTRefinement.StatisticalSender otReference senderPrivacyError
  ioSecure : NativeIORefinement.SecureQuantum ioReference
  receiverError_negligible : Negligible receiverError
  senderError_negligible : Negligible senderError
  senderPrivacyError_negligible : Negligible senderPrivacyError
  ioError_negligible : Negligible ioError

theorem classical_ind_from_reference_primitives
    {nativeCodeWidth : Nat → Nat}
    (obfuscate : ClassicalOracleBackend.Family
      (fun lam => 3*UniversalNand.descriptionBits (lam+1) (lam+3)) nativeCodeWidth)
    (hObfuscate : ClassicalOracleBackend.PolynomialFamily obfuscate)
    (evaluator : EvaluatorFamily (IOFamily.standard obfuscate hObfuscate)) (ot : OTFamily)
    (h : ClassicalPremises (IOFamily.standard obfuscate hObfuscate) ot)
    (hPerfect : evaluator.Perfect)
    {stateWidth : Nat → Nat}
    (A : ∀ N, EncodedINDClassical.Adversary
      (EncodedINDClassicalNative.Family.publicWidth obfuscate hObfuscate evaluator ot N+0)
      (EncodedINDClassicalNative.Family.ciphertextWidth obfuscate hObfuscate evaluator ot N)
      (stateWidth N))
    (hA : EncodedINDClassical.Adversary.Polynomial A) :
    NegligibleOnProtectedRoles id
      (EncodedINDClassicalNative.Family.advantage obfuscate hObfuscate evaluator ot A) := by
  exact EncodedINDClassicalNative.Main.constructed_absolute_ind_negligible_on_legal_indices
    obfuscate hObfuscate evaluator ot A hA
    (h.otRefines.toClassical h.receiverSecure h.senderPrivate
      h.receiverError_negligible h.senderError_negligible h.senderPrivacyError_negligible _ _)
    (h.ioRefines.toClassical h.ioSecure h.ioError_negligible _)
    (h.ioRefines.toClassical h.ioSecure h.ioError_negligible _) hPerfect

theorem quantum_ind_from_reference_primitives
    {nativeCodeWidth : Nat → Nat}
    (obfuscate : ClassicalOracleBackend.Family
      (fun lam => 3*UniversalNand.descriptionBits (lam+1) (lam+3)) nativeCodeWidth)
    (hObfuscate : ClassicalOracleBackend.PolynomialFamily obfuscate)
    (evaluator : EvaluatorFamily (IOFamily.standard obfuscate hObfuscate)) (ot : OTFamily)
    (h : QuantumPremises (IOFamily.standard obfuscate hObfuscate) ot)
    (hPerfect : evaluator.Perfect)
    (A : ∀ N, EncodedINDTwoStage.Adversary
      (EncodedINDNative.Family.publicWidth obfuscate hObfuscate evaluator ot N+0)
      (EncodedINDNative.Family.ciphertextWidth obfuscate hObfuscate evaluator ot N))
    (hA : EncodedINDTwoStage.Adversary.Polynomial A) :
    NegligibleOnProtectedRoles id
      (EncodedINDNative.Family.advantage obfuscate hObfuscate evaluator ot A) := by
  exact EncodedINDNative.Main.constructed_absolute_ind_negligible_on_legal_indices
    obfuscate hObfuscate evaluator ot A hA
    (h.otRefines.toQuantum h.receiverSecure h.senderPrivate
      h.receiverError_negligible h.senderError_negligible h.senderPrivacyError_negligible _ _)
    (h.ioRefines.toQuantum h.ioSecure h.ioError_negligible _)
    (h.ioRefines.toQuantum h.ioSecure h.ioError_negligible _) hPerfect

end NuSeal.NativePrimitiveCorrespondence
