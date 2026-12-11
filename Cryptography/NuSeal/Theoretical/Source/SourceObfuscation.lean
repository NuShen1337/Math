import Theoretical.Transfer.MaskedSourceReduction
import Theoretical.Transfer.CryptographicKernels
import Theoretical.Source.SourceEncoding

namespace NuSeal
open FiniteRealLaw RingEncoding

/-- Source circuits and unrestricted point circuits share one public program
class. The point constructor does not mention the source problem. -/
inductive SourceProgram (Instance : Type*) (ell : Nat) where
  | source (sourceInstance : Instance) (hash : IsolationOutcome ell) (mask : BinaryWord ell)
  | point (target : BinaryWord ell)

def SourceProgram.eval {Instance : Type*} {ell : Nat}
    (verify : Instance → BinaryWord ell → Bool) : SourceProgram Instance ell → BinaryWord ell → Bool
  | .source sourceInstance hash mask => maskedSourceVerifier (verify sourceInstance) hash mask
  | .point target => pointVerifier target

/-- Public source padding must really serialize both constructors and certify
their semantics at one common capacity. This is an implementation obligation;
it is not an iO, KE, or source-hardness assumption. -/
structure SourcePaddedCompiler {Instance : Type*} {ell : Nat}
    (verify : Instance → BinaryWord ell → Bool) (Executable : Type*) (capacity : Nat) where
  compile : SourceProgram Instance ell → Executable
  run : Executable → BinaryWord ell → Bool
  size : Executable → Nat
  correct : ∀ p, run (compile p) = p.eval verify
  padded : ∀ p, size (compile p) = capacity

def SourceIOBound {Executable Code : Type*} [Fintype Code] {ell : Nat}
    (run : Executable → BinaryWord ell → Bool) (size : Executable → Nat)
    (obfuscate : Executable → FiniteRealLaw Code)
    (allowed : Test Code → Prop) (delta : ℝ) : Prop :=
  ∀ p q, size p = size q → run p = run q →
    KernelComparison allowed delta (obfuscate p) (obfuscate q)

def SourceIOCorrect {Executable Code : Type*} [Fintype Code] {ell : Nat}
    (run : Executable → BinaryWord ell → Bool)
    (obfuscate : Executable → FiniteRealLaw Code)
    (execute : Code → BinaryWord ell → Bool) : Prop :=
  ∀ program code, 0 < (obfuscate program).weight code → execute code = run program

/-- Every remaining public field is regenerated from the challenge code. The
challenge itself is retained in the view; no old matrix/field tuple is reused. -/
noncomputable def regenerateView {Code Rest : Type*} [Fintype Code] [Fintype Rest]
    (codeLaw : FiniteRealLaw Code) (rebuild : Code → FiniteRealLaw Rest) :
    FiniteRealLaw (Code × Rest) := codeLaw.joint rebuild

/-- The exact full source-iO test, including all fresh public regeneration and
the final public Boolean test. It has no unique-witness argument. -/
noncomputable def sourceIOTest {Code Rest : Type*} [Fintype Rest]
    (rebuild : Code → FiniteRealLaw Rest) (test : Code × Rest → Bool) : Test Code :=
  fun code => (rebuild code).map (fun rest => test (code, rest))

theorem regenerated_acceptance {Code Rest : Type*} [Fintype Code] [Fintype Rest]
    (law : FiniteRealLaw Code) (rebuild : Code → FiniteRealLaw Rest)
    (test : Code × Rest → Bool) :
    (regenerateView law rebuild).testAcceptance test =
      law.kernelAcceptance (sourceIOTest rebuild test) := by
  simp only [regenerateView, testAcceptance, prob_joint, kernelAcceptance_eq,
    sourceIOTest, prob_map, id_eq]

/-- The source endpoint follows from one accepted equal-function/equal-size
iO comparison of the actual programs, using one complete admitted test. -/
theorem source_endpoint_from_io
    {Instance Executable Code Rest : Type*} [Fintype Code] [Fintype Rest] {ell : Nat}
    (verify : Instance → BinaryWord ell → Bool) (capacity : Nat)
    (compiler : SourcePaddedCompiler verify Executable capacity)
    (obfuscate : Executable → FiniteRealLaw Code) (rebuild : Code → FiniteRealLaw Rest)
    (test : Code × Rest → Bool) (allowed : Test Code → Prop) (delta : ℝ)
    (hio : SourceIOBound compiler.run compiler.size obfuscate allowed delta)
    (hadmissible : allowed (sourceIOTest rebuild test))
    (sourceInstance : Instance) (hash : IsolationOutcome ell) (mask target : BinaryWord ell)
    (heq : maskedSourceVerifier (verify sourceInstance) hash mask = pointVerifier target) :
    |(regenerateView (obfuscate (compiler.compile (.source sourceInstance hash mask))) rebuild).testAcceptance test -
      (regenerateView (obfuscate (compiler.compile (.point target))) rebuild).testAcceptance test| ≤ delta := by
  rw [regenerated_acceptance, regenerated_acceptance]
  apply hio _ _ _ _ _ hadmissible
  · rw [compiler.padded, compiler.padded]
  · rw [compiler.correct, compiler.correct]
    exact heq

/-- On each successful hash slice, first average the newly sampled mask.
Only after this averaging is the point endpoint the uniform KeySim point law. -/
theorem isolated_regeneration_comparison
    {Instance Executable Code Rest : Type*} [Fintype Code] [Fintype Rest] {ell : Nat}
    (verify : Instance → BinaryWord ell → Bool) (capacity : Nat)
    (compiler : SourcePaddedCompiler verify Executable capacity)
    (obfuscate : Executable → FiniteRealLaw Code) (rebuild : Code → FiniteRealLaw Rest)
    (test : Code × Rest → Bool) (allowed : Test Code → Prop) (delta : ℝ)
    (hio : SourceIOBound compiler.run compiler.size obfuscate allowed delta)
    (hadmissible : allowed (sourceIOTest rebuild test))
    (sourceInstance : Instance) (hash : IsolationOutcome ell)
    (hisolated : isolationCount (verifierSolutions (verify sourceInstance)) hash = 1) :
    |((uniform (BinaryWord ell)).joint (fun mask =>
        regenerateView (obfuscate (compiler.compile (.source sourceInstance hash mask))) rebuild)).prob
        (fun outcome => test outcome.2 = true) -
      ((uniform (BinaryWord ell)).joint (fun target =>
        regenerateView (obfuscate (compiler.compile (.point target))) rebuild)).prob
        (fun outcome => test outcome.2 = true)| ≤ delta := by
  apply isolated_source_point_comparison (verify sourceInstance) hash hisolated
    (fun mask => regenerateView (obfuscate (compiler.compile (.source sourceInstance hash mask))) rebuild)
    (fun target => regenerateView (obfuscate (compiler.compile (.point target))) rebuild)
    test delta
  intro mask target heq
  exact source_endpoint_from_io verify capacity compiler obfuscate rebuild test allowed delta
    hio hadmissible sourceInstance hash mask target heq

theorem joint_positive_first_weight {A B : Type*} [Fintype A] [Fintype B]
    (mu : FiniteRealLaw A) (K : A → FiniteRealLaw B) (a : A) (b : B)
    (h : 0 < (mu.joint K).weight (a, b)) : 0 < mu.weight a := by
  by_contra ha
  have ha' : mu.weight a ≤ 0 := le_of_not_gt ha
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg ha' ((K a).nonneg b))) h

/-- Perfect iO functionality and every-answer extraction for the actual code
turn an accepted compiled witness into a source-verifier answer. The source
solver receives only the public code/transcript and its own mask, never the
isolated witness used in the comparison proof. -/
theorem supported_source_extraction_sound
    {Instance Executable Code Rest : Type*} [Fintype Code] [Fintype Rest] {ell : Nat}
    (verify : Instance → BinaryWord ell → Bool) (capacity : Nat)
    (compiler : SourcePaddedCompiler verify Executable capacity)
    (obfuscate : Executable → FiniteRealLaw Code) (execute : Code → BinaryWord ell → Bool)
    (rebuild : Code → FiniteRealLaw Rest) (test : Code × Rest → Bool)
    (extract : Code × Rest → BinaryWord ell)
    (hcorrect : SourceIOCorrect compiler.run obfuscate execute)
    (hext : ∀ code rest, 0 < (rebuild code).weight rest → test (code, rest) = true →
      execute code (extract (code, rest)) = true)
    (sourceInstance : Instance) (hash : IsolationOutcome ell) (mask : BinaryWord ell)
    (out : Code × Rest)
    (hsupport : 0 < (regenerateView
      (obfuscate (compiler.compile (.source sourceInstance hash mask))) rebuild).weight out)
    (haccept : test out = true) : verify sourceInstance (extract out + mask) = true := by
  have hq := joint_positive_first_weight _ rebuild out.1 out.2 hsupport
  have hr := joint_positive_conditional_weight _ rebuild out.1 out.2 hsupport
  have hex := hext out.1 out.2 hr haccept
  rw [hcorrect _ _ hq, compiler.correct] at hex
  exact maskedSourceVerifier_sound (verify sourceInstance) hash mask (extract out) hex

end NuSeal
