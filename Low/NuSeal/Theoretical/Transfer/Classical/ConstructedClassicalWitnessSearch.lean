import Theoretical.Transfer.ConstructedSourceMenu
import Theoretical.Source.SeededSourceInterfaceClassicalSearchInstantiatedMain

/-! Source-interface-free accepted-public-witness search on the original full
KeyGen law. The public verifier tests the actual finite witness output.
The source map and complete menu gate envelope are constructed internally.
Native security and perfect evaluator hypotheses remain explicit; no claim
about arbitrary decryption-equivalent keys is made. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
noncomputable section
namespace NuSeal.EncodedOriginalSearchClassicalInstantiatedMain
open EncodedOracleDAG FiniteRealLaw WrapperResources
open EncodedOriginalNativeRoles EncodedOriginalNativeIOBounds EncodedOriginalNativeEvaluator
open EncodedClassicalOriginalNativeOTSecurity EncodedOriginalInstantiatedConfiguration

variable {nativeCodeWidth : Nat → Nat}
  (obfuscate : ClassicalOracleBackend.Family
    (fun lam => 3*UniversalNand.descriptionBits (lam+1) (lam+3)) nativeCodeWidth)
  (hObfuscate : ClassicalOracleBackend.PolynomialFamily obfuscate)
  (evaluator : EvaluatorFamily (IOFamily.standard obfuscate hObfuscate)) (ot : OTFamily)

variable (search : ∀ N, Searcher obfuscate hObfuscate evaluator ot N)

variable
  (hOT : EncodedClassicalOriginalNativeOTSecurity.NativeSecurity ot otRole otRole)
  (hsourceSecurity : EncodedClassicalOriginalNativeIOBounds.SecureOn (IOFamily.standard obfuscate hObfuscate)
    (configuration obfuscate hObfuscate evaluator ot).sourceRole)
  (hPerfect : evaluator.Perfect)
  (hsearch : ClassicalOracleBackend.PolynomialFamily search)
  (Ce de : Nat) (hCe : 0<Ce)

include hOT hsourceSecurity hPerfect hsearch hCe in
theorem constructed_legal_average_fullKeyGen_search_indices_finite :
    {N | ∃ hlegal : ActualRoleLegalIndex N,
      (inverseThreshold Ce de N : ℝ) ≤
        fullKeyGenSuccess obfuscate hObfuscate evaluator ot search N hlegal.1}.Finite := by
  obtain ⟨C,d,Ag,jg,hC,hd,hmenu⟩ := ConstructedSourceMenu.native_all_menu_interfaces ot
  obtain ⟨reduce,hyes,hno,hgates⟩ := hmenu 1
  exact seeded_legal_average_fullKeyGen_search_indices_finite
    obfuscate hObfuscate evaluator ot search hOT hsourceSecurity hPerfect hsearch Ce de hCe
    C d 0 Ag 0 jg hC hd reduce (fun lam _ i=>hyes lam i) (fun lam _ i=>hno lam i) hgates

end NuSeal.EncodedOriginalSearchClassicalInstantiatedMain
#print axioms NuSeal.EncodedOriginalSearchClassicalInstantiatedMain.constructed_legal_average_fullKeyGen_search_indices_finite
