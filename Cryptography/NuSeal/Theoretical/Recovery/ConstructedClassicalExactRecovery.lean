import Theoretical.Transfer.ConstructedSourceMenu
import Theoretical.Source.SeededSourceInterfaceClassicalExactRecoveryMain

/-! Final native conclusion with the source circuits, all-key semantics and
all-menu polynomial bounds supplied by the proved construction. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
noncomputable section
namespace NuSeal.EncodedExactRecoveryClassicalMain
open EncodedOracleDAG FiniteRealLaw WrapperResources EncodedExactRecovery
open EncodedOriginalNativeRoles EncodedOriginalNativeIOBounds EncodedOriginalNativeEvaluator
open EncodedClassicalOriginalNativeOTSecurity EncodedOriginalInstantiatedConfiguration

attribute [local irreducible] quantumAdapter classicalAdapter QuantumOracleBackend.flatCompile
  QuantumOracleBackend.Primitive.flatSequence

variable {nativeCodeWidth : Nat → Nat}
  (obfuscate : ClassicalOracleBackend.Family
    (fun lam => 3*UniversalNand.descriptionBits (lam+1) (lam+3)) nativeCodeWidth)
  (hObfuscate : ClassicalOracleBackend.PolynomialFamily obfuscate)
  (evaluator : EvaluatorFamily (IOFamily.standard obfuscate hObfuscate)) (ot : OTFamily)

variable (recover : ∀ N, Recoverer obfuscate hObfuscate evaluator ot N)

variable
  (hOT : EncodedClassicalOriginalNativeOTSecurity.NativeSecurity ot otRole otRole)
  (hsourceSecurity : EncodedClassicalOriginalNativeIOBounds.SecureOn (IOFamily.standard obfuscate hObfuscate)
    (configuration obfuscate hObfuscate evaluator ot).sourceRole)
  (hPerfect : evaluator.Perfect)
  (hrecover : ClassicalOracleBackend.PolynomialFamily recover)
  (Ce de : Nat) (hCe : 0<Ce)

include hOT hsourceSecurity hPerfect hrecover hCe in
theorem constructed_legal_average_exact_retained_key_indices_finite :
    {N | ∃ hlegal : ActualRoleLegalIndex N,
      (inverseThreshold Ce de N : ℝ) ≤
        fullKeyGenExactSuccess obfuscate hObfuscate evaluator ot recover N hlegal.1}.Finite := by
  obtain ⟨C,d,Ag,jg,hC,hd,hmenu⟩ := ConstructedSourceMenu.native_all_menu_interfaces ot
  obtain ⟨reduce,hyes,hno,hgates⟩ := hmenu 1
  exact seeded_legal_average_exact_retained_key_indices_finite
    obfuscate hObfuscate evaluator ot recover hOT hsourceSecurity hPerfect hrecover Ce de hCe
    C d 0 Ag 0 jg hC hd reduce (fun lam _ i=>hyes lam i) (fun lam _ i=>hno lam i) hgates

end NuSeal.EncodedExactRecoveryClassicalMain
#print axioms NuSeal.EncodedExactRecoveryClassicalMain.constructed_legal_average_exact_retained_key_indices_finite
