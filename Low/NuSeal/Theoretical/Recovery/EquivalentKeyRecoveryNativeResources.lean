import Theoretical.Recovery.EquivalentKeyNativeEncryptionResources
import Theoretical.Recovery.EquivalentKeyRecoveryNativeData

/-! The actual fixed native encryption family satisfies the complete physical
polynomial bound. Neither adversary data nor a sampling certificate is used. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace NuSeal.EquivalentKeyRecoveryNativeData
open EncodedOracleDAG WrapperResources
open EncodedOriginalNativeRoles EncodedOriginalNativeIOBounds EncodedOriginalNativeEvaluator
open EncodedOriginalInstantiatedConfiguration EncodedOriginalQuantumPrograms

variable {nativeCodeWidth : Nat → Nat}
  (obfuscate : ClassicalOracleBackend.Family
    (fun lam => 3*UniversalNand.descriptionBits (lam+1) (lam+3)) nativeCodeWidth)
  (hObfuscate : ClassicalOracleBackend.PolynomialFamily obfuscate)
  (evaluator : EvaluatorFamily (IOFamily.standard obfuscate hObfuscate)) (ot : OTFamily)

/-- Every primitive used by honest encryption is polynomial by the native
algorithm records and the configuration's already proved role bounds. -/
theorem encryption_polynomial : ClassicalOracleBackend.PolynomialFamily
    (encryption obfuscate hObfuscate evaluator ot) := by
  let cfg := configuration obfuscate hObfuscate evaluator ot
  let io := IOFamily.standard obfuscate hObfuscate
  have hgc : ClassicalOracleBackend.PolynomialFamily
      (gcAlgorithms obfuscate hObfuscate evaluator ot) :=
    io.gcProgram_polynomialFamily cfg.gcRole cfg.gcPolynomial
      (fun N => EncodedSourceIOPins.originalGCSeed
        (graph obfuscate hObfuscate evaluator ot N) N
        (payloadWidth (graph obfuscate hObfuscate evaluator ot N) N)
        (ot.receiverTape (otRole N))) cfg.gcInputFits cfg.gcGateFits
  exact EquivalentKeyNativeEncryption.Original.primitive_polynomial
    (graph obfuscate hObfuscate evaluator ot)
    (fun N => ot.programs (otRole N))
    (gcAlgorithms obfuscate hObfuscate evaluator ot)
    (fun N => ot.image (otRole N))
    (graph_polynomial obfuscate hObfuscate evaluator ot)
    (polynomiallyBounded_comp ot.receiverTape_poly otRole_polynomial)
    (polynomiallyBounded_comp ot.keyWidth_poly otRole_polynomial)
    (polynomiallyBounded_comp ot.firstGates_poly otRole_polynomial)
    (polynomiallyBounded_comp ot.keyWidth_poly otRole_polynomial)
    (polynomiallyBounded_comp io.nativeCodeWidth_poly cfg.gcPolynomial)
    (polynomiallyBounded_comp ot.responseWidth_poly otRole_polynomial)
    (polynomiallyBounded_comp ot.senderTape_poly otRole_polynomial)
    (polynomiallyBounded_comp ot.senderGates_poly otRole_polynomial) hgc

end NuSeal.EquivalentKeyRecoveryNativeData

#print axioms NuSeal.EquivalentKeyRecoveryNativeData.encryption_polynomial
