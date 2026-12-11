import Theoretical.Transfer.Classical.ClassicalOracleBackendResources
import Theoretical.Primitives.EncodedKEHybridAdmissionClass

/-! Classical admission requires an actual finite fair-tape NAND program.
The complete physical resource bound is fixed before any public advice.
No quantum-test realizability premise occurs in this interface. -/
noncomputable section
namespace NuSeal.EncodedClassicalOriginalAdmission
open EncodedOracleDAG FiniteRealLaw WrapperResources

/-- One Boolean challenge test with a concrete bounded-program witness. -/
def AllowedTest (bound : Monomial) (N width : Nat) (test : Test (Bits width)) : Prop :=
  ∃ program : ClassicalOracleBackend.Primitive width 1,
    ClassicalOracleBackend.measuredResource program ≤ bound.eval N ∧
      ∀ challenge, (program.law challenge).map (fun y => y 0) = test challenge

/-- Increasing a fixed resource envelope preserves each original test. -/
theorem AllowedTest.mono {small large : Monomial} {N width : Nat}
    {test : Test (Bits width)} (hbound : small.eval N ≤ large.eval N)
    (h : AllowedTest small N width test) : AllowedTest large N width test := by
  obtain ⟨program,hprogram,hexact⟩ := h
  exact ⟨program,hprogram.trans hbound,hexact⟩

/-- Selecting any admitted test at every index gives one genuinely polynomial
family of finite classical programs, with the same bound fixed before those choices. -/
theorem allowedTest_family_programs {width : Nat → Nat} (bound : Monomial)
    (test : ∀ N, Test (Bits (width N)))
    (hadmitted : ∀ N, AllowedTest bound N (width N) (test N)) :
    ∃ program : ClassicalOracleBackend.Family width (fun _ => 1),
      ClassicalOracleBackend.PolynomialFamily program ∧
        ∀ N challenge, ((program N).law challenge).map (fun y => y 0) = test N challenge := by
  choose program hbound hexact using hadmitted
  exact ⟨program,⟨bound,hbound⟩,hexact⟩

end NuSeal.EncodedClassicalOriginalAdmission

#print axioms NuSeal.EncodedClassicalOriginalAdmission.AllowedTest
#print axioms NuSeal.EncodedClassicalOriginalAdmission.AllowedTest.mono
#print axioms NuSeal.EncodedClassicalOriginalAdmission.allowedTest_family_programs
