import Theoretical.Primitives.EncodedOTSupportMenuSparse
import Theoretical.Transfer.Classical.EncodedClassicalOriginalBackendFamilies
import Theoretical.Transfer.Classical.EncodedClassicalOriginalSecurityEnvelopes

/-! The full fixed support menu compiled to genuine fair-tape NAND code.
All original menu coordinates and independent source calls are retained. The
quantum inclusion below identifies laws only; no quantum security is used. -/
noncomputable section
namespace NuSeal.EncodedClassicalOriginalMenu
open EncodedOracleDAG FiniteRealLaw WrapperResources
open EncodedClassicalOriginalSecurityEnvelopes

variable {count keyWidth : Nat} (inputWidth answerWidth : Fin count → Nat)

abbrev Implementation :=
  ClassicalOracleBackend.Implementation (EncodedOTSupportMenu.signature inputWidth answerWidth)

def toQuantum (impl : Implementation inputWidth answerWidth) :
    EncodedOTSupportMenu.Implementation inputWidth answerWidth :=
  fun i => QuantumOracleBackend.fromClassical (impl i)

theorem semantics_toQuantum (impl : Implementation inputWidth answerWidth) :
    ClassicalOracleBackend.semantics impl =
      QuantumOracleBackend.semantics (toQuantum inputWidth answerWidth impl) := by
  funext i x
  exact (QuantumOracleBackend.fromClassical_law (impl i) x).symm

/-- Actual classical compilation of the unchanged all-coordinate DAG. -/
def compile (impl : Implementation inputWidth answerWidth)
    (reduce : ∀ i, NandArithmetic.Circuit keyWidth (inputWidth i)) :
    ClassicalOracleBackend.Primitive keyWidth 1 :=
  ClassicalOracleBackend.compiledPrimitive impl
    (EncodedOTSupportMenu.receiver inputWidth answerWidth reduce)

/-- Pointwise output-law equality, with actual classical source sites. -/
theorem compile_law_eq (impl : Implementation inputWidth answerWidth)
    (reduce : ∀ i, NandArithmetic.Circuit keyWidth (inputWidth i)) (key : Bits keyWidth) :
    (compile inputWidth answerWidth impl reduce).law key =
      (EncodedOTSupportMenu.compile inputWidth answerWidth
        (toQuantum inputWidth answerWidth impl) reduce).law key := by
  rw [compile, ClassicalOracleBackend.compiledPrimitive_law, semantics_toQuantum,
    EncodedOTSupportMenu.compile, QuantumOracleBackend.flatCompile_law]

/-- The full independent-sample menu law, including its ordinary NAND OR. -/
theorem compile_law (impl : Implementation inputWidth answerWidth)
    (reduce : ∀ i, NandArithmetic.Circuit keyWidth (inputWidth i)) (key : Bits keyWidth) :
    (compile inputWidth answerWidth impl reduce).law key =
      (EncodedOTSupportMenu.freshRun inputWidth answerWidth
        (toQuantum inputWidth answerWidth impl) reduce key).map
          (fun bits _ => OTSupportReduction.menuOr bits) := by
  rw [compile_law_eq, EncodedOTSupportMenu.compile_law]

def compiledAcceptance {RT : Type*} [Fintype RT]
    (tapeLaw : FiniteRealLaw RT) (first : Bool → RT → Bits keyWidth)
    (impl : Implementation inputWidth answerWidth)
    (reduce : ∀ i, NandArithmetic.Circuit keyWidth (inputWidth i)) (choice : Bool) : ℝ :=
  tapeLaw.expect (fun tape =>
    ((compile inputWidth answerWidth impl reduce).law (first choice tape)).testAcceptance
      (fun bits => bits 0))

def compiledGap {RT : Type*} [Fintype RT]
    (tapeLaw : FiniteRealLaw RT) (first : Bool → RT → Bits keyWidth)
    (impl : Implementation inputWidth answerWidth)
    (reduce : ∀ i, NandArithmetic.Circuit keyWidth (inputWidth i)) : ℝ :=
  compiledAcceptance inputWidth answerWidth tapeLaw first impl reduce false -
    compiledAcceptance inputWidth answerWidth tapeLaw first impl reduce true

theorem compiledAcceptance_eq_kernel {RT : Type*} [Fintype RT]
    (tapeLaw : FiniteRealLaw RT) (first : Bool → RT → Bits keyWidth)
    (impl : Implementation inputWidth answerWidth)
    (reduce : ∀ i, NandArithmetic.Circuit keyWidth (inputWidth i)) (choice : Bool) :
    compiledAcceptance inputWidth answerWidth tapeLaw first impl reduce choice =
      (tapeLaw.map (first choice)).kernelAcceptance
        (programTest (compile inputWidth answerWidth impl reduce)) := by
  simp only [compiledAcceptance, kernelAcceptance_eq, expect_map, programTest,
    testAcceptance, prob_map, id_eq]

theorem compiledGap_eq_kernel {RT : Type*} [Fintype RT]
    (tapeLaw : FiniteRealLaw RT) (first : Bool → RT → Bits keyWidth)
    (impl : Implementation inputWidth answerWidth)
    (reduce : ∀ i, NandArithmetic.Circuit keyWidth (inputWidth i)) :
    compiledGap inputWidth answerWidth tapeLaw first impl reduce =
      (tapeLaw.map (first false)).kernelAcceptance
          (programTest (compile inputWidth answerWidth impl reduce)) -
      (tapeLaw.map (first true)).kernelAcceptance
          (programTest (compile inputWidth answerWidth impl reduce)) := by
  simp only [compiledGap, compiledAcceptance_eq_kernel]

theorem compiledGap_eq_quantum {RT : Type*} [Fintype RT]
    (tapeLaw : FiniteRealLaw RT) (first : Bool → RT → Bits keyWidth)
    (impl : Implementation inputWidth answerWidth)
    (reduce : ∀ i, NandArithmetic.Circuit keyWidth (inputWidth i)) :
    compiledGap inputWidth answerWidth tapeLaw first impl reduce =
      EncodedOTSupportMenu.compiledGap inputWidth answerWidth tapeLaw first
        (toQuantum inputWidth answerWidth impl) reduce := by
  simp only [compiledGap, compiledAcceptance, EncodedOTSupportMenu.compiledGap,
    EncodedOTSupportMenu.compiledAcceptance, compile_law_eq]

end NuSeal.EncodedClassicalOriginalMenu

#print axioms NuSeal.EncodedClassicalOriginalMenu.Implementation
#print axioms NuSeal.EncodedClassicalOriginalMenu.toQuantum
#print axioms NuSeal.EncodedClassicalOriginalMenu.semantics_toQuantum
#print axioms NuSeal.EncodedClassicalOriginalMenu.compile
#print axioms NuSeal.EncodedClassicalOriginalMenu.compile_law_eq
#print axioms NuSeal.EncodedClassicalOriginalMenu.compile_law
#print axioms NuSeal.EncodedClassicalOriginalMenu.compiledAcceptance
#print axioms NuSeal.EncodedClassicalOriginalMenu.compiledGap
#print axioms NuSeal.EncodedClassicalOriginalMenu.compiledAcceptance_eq_kernel
#print axioms NuSeal.EncodedClassicalOriginalMenu.compiledGap_eq_kernel
#print axioms NuSeal.EncodedClassicalOriginalMenu.compiledGap_eq_quantum
