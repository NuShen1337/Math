import Theoretical.Transfer.ConstructedSourceMenu
import Theoretical.Source.SeededSourceInterfaceQuantumINDNativeMain

/-! Final native conclusion with the source circuits, all-key semantics and
all-menu polynomial bounds supplied by the proved construction. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
noncomputable section
namespace NuSeal.EncodedINDNative.Main
open EncodedOracleDAG FiniteRealLaw WrapperResources
open EncodedOriginalNativeRoles EncodedOriginalNativeIOBounds EncodedOriginalNativeEvaluator
open EncodedOriginalInstantiatedConfiguration EncodedOriginalQuantumPrograms
open EncodedINDTwoStage EncodedINDNative.Family

variable {nativeCodeWidth : Nat → Nat}
  (obfuscate : ClassicalOracleBackend.Family
    (fun lam => 3*UniversalNand.descriptionBits (lam+1) (lam+3)) nativeCodeWidth)
  (hObfuscate : ClassicalOracleBackend.PolynomialFamily obfuscate)
  (evaluator : EvaluatorFamily (IOFamily.standard obfuscate hObfuscate)) (ot : OTFamily)
  (A : ∀ N, Adversary (publicWidth obfuscate hObfuscate evaluator ot N+0)
    (ciphertextWidth obfuscate hObfuscate evaluator ot N))
  (hA : Adversary.Polynomial A)
  (hOT : EncodedOriginalNativeOTSecurity.NativeSecurity ot otRole otRole)
  (hsourceSecurity : EncodedOriginalNativeIOBounds.IOFamily.SecureOn
    (IOFamily.standard obfuscate hObfuscate)
    (configuration obfuscate hObfuscate evaluator ot).sourceRole)
  (hgcSecurity : EncodedOriginalNativeIOBounds.IOFamily.SecureOn
    (IOFamily.standard obfuscate hObfuscate)
    (configuration obfuscate hObfuscate evaluator ot).gcRole)
  (hPerfect : evaluator.Perfect)

include hA hOT hsourceSecurity hgcSecurity hPerfect in
theorem constructed_absolute_ind_negligible_on_legal_indices :
    NegligibleOnProtectedRoles id (advantage obfuscate hObfuscate evaluator ot A) := by
  obtain ⟨C,d,Ag,jg,hC,hd,hmenu⟩ := ConstructedSourceMenu.native_all_menu_interfaces ot
  obtain ⟨reduce,hyes,hno,hgates⟩ := hmenu 1
  exact seeded_absolute_ind_negligible_on_legal_indices
    obfuscate hObfuscate evaluator ot A hA hOT hsourceSecurity hgcSecurity hPerfect
    C d 0 Ag 0 jg hC hd reduce (fun lam _ i=>hyes lam i) (fun lam _ i=>hno lam i) hgates

end NuSeal.EncodedINDNative.Main
#print axioms NuSeal.EncodedINDNative.Main.constructed_absolute_ind_negligible_on_legal_indices
