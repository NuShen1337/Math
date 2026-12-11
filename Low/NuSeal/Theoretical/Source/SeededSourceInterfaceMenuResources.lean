import Theoretical.Transfer.ConstantSeededMenuSource
import Theoretical.Transfer.Encoded.EncodedOriginalConditionalMenu
import Theoretical.Transfer.Classical.EncodedClassicalOriginalConditionalMenu

set_option backward.isDefEq.respectTransparency false

/-! Full all-menu resource admission and exact original-key receiver laws for
internally seeded reduction circuits, including zero-width primitive keys. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace NuSeal.Exploration.SeededSourceInterfaceMenuResources
open EncodedOracleDAG FiniteRealLaw WrapperResources EncodedOTSupportMenu
open scoped BigOperators

 theorem actual_source_compileQ_polynomialFamily (C d D Ag kg jg : Nat) (hC : 16≤C)
    {keyWidth : Nat → Nat}
    (source : ∀ M (hM : 16≤M),
      QuantumOracleBackend.Primitive (matrixWidth M) (answerWidth M hM+1))
    (reduce : ∀ lam i, NandArithmetic.Circuit (keyWidth lam+1) (actualInputWidth C d D lam i))
    (hkey : PolynomiallyBounded keyWidth)
    (hreduce : ∀ lam i, (reduce lam i).gates ≤
      Ag*(actualSize C d D lam i+1)^kg*(lam+1)^jg)
    (hsource : ∃ bound : Monomial, ∀ M (hM : 16≤M),
      (source M hM).measuredResource ≤ bound.eval M) :
    QuantumOracleBackend.PolynomialFamily (fun lam =>
      ConstantSeededMenu.compileQ (actualInputWidth C d D lam) (actualAnswerWidth C d D lam hC)
        (fun i => source _ (actualSize_ge_sixteen C d D lam hC i)) (reduce lam)) := by
  obtain ⟨bound,hbound⟩ := hsource
  apply ConstantSeededMenu.compileQ_polynomialFamily
    (actualInputWidth C d D) (fun lam => actualAnswerWidth C d D lam hC) reduce hkey
    (menu_count_polynomiallyBounded C d D (actualCount C d D) (fun _ => by simp [actualCount]))
    (menu_fin_sum_polynomiallyBounded C d D Ag kg jg (actualCount C d D)
      (actualSize C d D) (fun lam i => (reduce lam i).gates)
      (fun _ => by simp [actualCount]) (actualSize_mem C d D) hreduce)
  apply menu_fin_sum_polynomiallyBounded C d D bound.coefficient bound.degree 0
    (actualCount C d D) (actualSize C d D) _ (fun _ => by simp [actualCount]) (actualSize_mem C d D)
  intro lam i
  simpa only [pow_zero,Nat.mul_one,Monomial.eval] using
    hbound _ (actualSize_ge_sixteen C d D lam hC i)

 theorem actual_source_compileC_polynomialFamily (C d D Ag kg jg : Nat) (hC : 16≤C)
    {keyWidth : Nat → Nat}
    (source : ∀ M (hM : 16≤M),
      ClassicalOracleBackend.Primitive (matrixWidth M) (answerWidth M hM+1))
    (reduce : ∀ lam i, NandArithmetic.Circuit (keyWidth lam+1) (actualInputWidth C d D lam i))
    (hkey : PolynomiallyBounded keyWidth)
    (hreduce : ∀ lam i, (reduce lam i).gates ≤
      Ag*(actualSize C d D lam i+1)^kg*(lam+1)^jg)
    (hsource : ∃ bound : Monomial, ∀ M (hM : 16≤M),
      (source M hM).measuredResource ≤ bound.eval M) :
    ClassicalOracleBackend.PolynomialFamily (fun lam =>
      ConstantSeededMenu.compileC (actualInputWidth C d D lam) (actualAnswerWidth C d D lam hC)
        (fun i => source _ (actualSize_ge_sixteen C d D lam hC i)) (reduce lam)) := by
  obtain ⟨bound,hbound⟩ := hsource
  apply ConstantSeededMenu.compileC_polynomialFamily
    (actualInputWidth C d D) (fun lam => actualAnswerWidth C d D lam hC) reduce hkey
    (menu_count_polynomiallyBounded C d D (actualCount C d D) (fun _ => by simp [actualCount]))
    (menu_fin_sum_polynomiallyBounded C d D Ag kg jg (actualCount C d D)
      (actualSize C d D) (fun lam i => (reduce lam i).gates)
      (fun _ => by simp [actualCount]) (actualSize_mem C d D) hreduce)
  apply menu_fin_sum_polynomiallyBounded C d D bound.coefficient bound.degree 0
    (actualCount C d D) (actualSize C d D) _ (fun _ => by simp [actualCount]) (actualSize_mem C d D)
  intro lam i
  simpa only [pow_zero,Nat.mul_one,Monomial.eval] using
    hbound _ (actualSize_ge_sixteen C d D lam hC i)

 theorem source_acceptance_eq_kernel {count k : Nat}
    (size : Fin count → Nat) (hsize : ∀ i,16≤size i)
    (reduce : ∀ i,NandArithmetic.Circuit (k+1) (matrixWidth (size i)))
    (solve : ∀ i,QuantumOracleBackend.Primitive (matrixWidth (size i))
      (answerWidth (size i) (hsize i)+1))
    {RT : Type*} [Fintype RT] (tapeLaw : FiniteRealLaw RT) (first : Bool → RT → Bits k)
    (choice : Bool) :
    OTSupportReduction.menuAcceptance tapeLaw first
      (ConstantSeededMenu.sourceRun size hsize reduce solve) choice =
      (tapeLaw.map (first choice)).kernelAcceptance
        (EncodedOriginalSecurityEnvelopes.programTest
          (ConstantSeededMenu.compileQ (fun i => matrixWidth (size i))
            (fun i => answerWidth (size i) (hsize i)) solve reduce)) := by
  rw [← ConstantSeededMenu.compileQ_source_experiment size hsize reduce solve tapeLaw first choice]
  simp only [kernelAcceptance_eq,expect_map,EncodedOriginalSecurityEnvelopes.programTest,
    testAcceptance,prob_map,id_eq]

 theorem source_acceptance_eq_classical_kernel {count k : Nat}
    (size : Fin count → Nat) (hsize : ∀ i,16≤size i)
    (reduce : ∀ i,NandArithmetic.Circuit (k+1) (matrixWidth (size i)))
    (solve : ∀ i,ClassicalOracleBackend.Primitive (matrixWidth (size i))
      (answerWidth (size i) (hsize i)+1))
    {RT : Type*} [Fintype RT] (tapeLaw : FiniteRealLaw RT) (first : Bool → RT → Bits k)
    (choice : Bool) :
    OTSupportReduction.menuAcceptance tapeLaw first
      (ConstantSeededMenu.sourceRun size hsize reduce
        (fun i => QuantumOracleBackend.fromClassical (solve i))) choice =
      (tapeLaw.map (first choice)).kernelAcceptance
        (EncodedClassicalOriginalSecurityEnvelopes.programTest
          (ConstantSeededMenu.compileC (fun i => matrixWidth (size i))
            (fun i => answerWidth (size i) (hsize i)) solve reduce)) := by
  rw [source_acceptance_eq_kernel]
  apply congrArg ((tapeLaw.map (first choice)).kernelAcceptance)
  funext key
  simp only [EncodedOriginalSecurityEnvelopes.programTest,
    EncodedClassicalOriginalSecurityEnvelopes.programTest,ConstantSeededMenu.compileC_law_eq_compileQ]
  rfl

end NuSeal.Exploration.SeededSourceInterfaceMenuResources
