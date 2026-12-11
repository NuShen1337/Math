import Theoretical.Recovery.EquivalentKeyNativeEncryption
import Theoretical.Transfer.Classical.EncodedINDClassicalNativeFamily

/-! A single public encryption family shared by the classical and quantum
key-recovery adapters. All honest roles are the already fixed native NuSeal
configuration; the algorithm receives the complete serialized public key. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace NuSeal.EquivalentKeyRecoveryNativeData
open EncodedOracleDAG FiniteRealLaw WrapperResources
open EncodedOriginalNativeRoles EncodedOriginalNativeIOBounds EncodedOriginalNativeEvaluator
open EncodedOriginalInstantiatedConfiguration EncodedOriginalQuantumPrograms

variable {nativeCodeWidth : Nat → Nat}
  (obfuscate : ClassicalOracleBackend.Family
    (fun lam => 3*UniversalNand.descriptionBits (lam+1) (lam+3)) nativeCodeWidth)
  (hObfuscate : ClassicalOracleBackend.PolynomialFamily obfuscate)
  (evaluator : EvaluatorFamily (IOFamily.standard obfuscate hObfuscate)) (ot : OTFamily)

abbrev publicWidth (N : Nat) :=
  EncodedINDClassicalNative.Family.publicWidth obfuscate hObfuscate evaluator ot N+0
abbrev ciphertextWidth :=
  EncodedINDClassicalNative.Family.ciphertextWidth obfuscate hObfuscate evaluator ot

def gcAlgorithms := EncodedClassicalOriginalNativeMain.gcAlgorithms ot
  (IOFamily.standard obfuscate hObfuscate)
  (configuration obfuscate hObfuscate evaluator ot).sourceRole otRole
  (configuration obfuscate hObfuscate evaluator ot).gcRole
  (graph obfuscate hObfuscate evaluator ot)
  (configuration obfuscate hObfuscate evaluator ot).gcInputFits
  (configuration obfuscate hObfuscate evaluator ot).gcGateFits

def encryption (N : Nat) : ClassicalOracleBackend.Primitive
    (publicWidth obfuscate hObfuscate evaluator ot N+1)
    (ciphertextWidth obfuscate hObfuscate evaluator ot N) :=
  EquivalentKeyNativeEncryption.Original.primitive
    (graph obfuscate hObfuscate evaluator ot N) (ot.programs (otRole N))
    (gcAlgorithms obfuscate hObfuscate evaluator ot N) (ot.image (otRole N))

end NuSeal.EquivalentKeyRecoveryNativeData
