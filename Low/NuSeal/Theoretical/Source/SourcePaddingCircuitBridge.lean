import Theoretical.Source.SourcePaddingCircuit

/-! # Concrete source-iO and every-answer interfaces

All circuit refinement and size claims below are derived from the executable
compiler. Only the genuine cryptographic assumptions remain as hypotheses.
-/
set_option maxHeartbeats 2000000
namespace NuSeal.SourcePaddingCircuit
open NandArithmetic SourceEncoding UniversalNand FiniteRealLaw

/-- A raw point is accepted regardless of source canonicality or satisfiability. -/
@[simp] theorem point_code_self {r d t : Nat} (B F : Nat)
    (p : BinaryWord (SourceEncoding.bitLength r d B)) :
    run (code (r := r) (d := d) (t := t) B F (.point p)) p = true := by
  rw [code_run]
  exact pointVerifier_self p

/-- Successful isolation provides the equal-function/equal-size iO pair only
in the proof. The compiler's source input has no slot for this witness. -/
theorem isolated_codes_equal {r d t : Nat} (B F : Nat) (a : Instance r t)
    (h : IsolationOutcome (SourceEncoding.bitLength r d B))
    (hi : isolationCount (verifierSolutions (verify (d := d) B F a)) h = 1) :
    ∃ w, verify (d := d) B F a w = true ∧ ∀ eta,
      size (code B F (.source a h eta)) = size (code (t := t) B F (.point (w + eta))) ∧
      run (code B F (.source a h eta)) = run (code (t := t) B F (.point (w + eta))) := by
  obtain ⟨w, hw, _⟩ := isolated_maskedSourceVerifier_eq_point (verify (d := d) B F a) h hi
  refine ⟨w, hw.1.1, fun eta => ⟨?_, ?_⟩⟩
  · simp only [code_size]
  · simpa only [code_run, SourceProgram.eval] using hw.2 eta

/-- The concrete compiler removes the former technical correct/padded premises
from the full regenerated-view source endpoint. -/
theorem endpoint_from_io
    {r d t : Nat} (B F : Nat)
    {Obfuscated Rest : Type*} [Fintype Obfuscated] [Fintype Rest]
    (obfuscate : Code (SourceEncoding.bitLength r d B + 2) (capacity r d t B) →
      FiniteRealLaw Obfuscated)
    (rebuild : Obfuscated → FiniteRealLaw Rest) (test : Obfuscated × Rest → Bool)
    (allowed : Test Obfuscated → Prop) (delta : ℝ)
    (hio : SourceIOBound run size obfuscate allowed delta)
    (hadmissible : allowed (sourceIOTest rebuild test))
    (a : Instance r t) (hash : IsolationOutcome (SourceEncoding.bitLength r d B))
    (mask target : BinaryWord (SourceEncoding.bitLength r d B))
    (heq : maskedSourceVerifier (verify (d := d) B F a) hash mask = pointVerifier target) :
    |(regenerateView (obfuscate (code B F (.source a hash mask))) rebuild).testAcceptance test -
      (regenerateView (obfuscate (code (t := t) B F (.point target))) rebuild).testAcceptance test| ≤ delta :=
by
  rw [regenerated_acceptance, regenerated_acceptance]
  apply hio _ _ _ _ _ hadmissible
  · simp only [code_size]
  · simpa only [code_run, SourceProgram.eval] using heq

/-- The compiler's source endpoint never receives the proof-side isolated point;
its independent mask average yields the complete uniform point endpoint. -/
theorem isolated_average_comparison
    {r d t : Nat} (B F : Nat)
    {Obfuscated Rest : Type*} [Fintype Obfuscated] [Fintype Rest]
    (obfuscate : Code (SourceEncoding.bitLength r d B + 2) (capacity r d t B) →
      FiniteRealLaw Obfuscated)
    (rebuild : Obfuscated → FiniteRealLaw Rest) (test : Obfuscated × Rest → Bool)
    (allowed : Test Obfuscated → Prop) (delta : ℝ)
    (hio : SourceIOBound run size obfuscate allowed delta)
    (hadmissible : allowed (sourceIOTest rebuild test))
    (a : Instance r t) (hash : IsolationOutcome (SourceEncoding.bitLength r d B))
    (hi : isolationCount (verifierSolutions (verify (d := d) B F a)) hash = 1) :
    |((uniform (BinaryWord (SourceEncoding.bitLength r d B))).joint (fun mask =>
        regenerateView (obfuscate (code B F (.source a hash mask))) rebuild)).prob
          (fun out => test out.2 = true) -
      ((uniform (BinaryWord (SourceEncoding.bitLength r d B))).joint (fun target =>
        regenerateView (obfuscate (code (t := t) B F (.point target))) rebuild)).prob
          (fun out => test out.2 = true)| ≤ delta :=
by
  apply isolated_source_point_comparison (verify (d := d) B F a) hash hi
    (fun mask => regenerateView (obfuscate (code B F (.source a hash mask))) rebuild)
    (fun target => regenerateView (obfuscate (code (t := t) B F (.point target))) rebuild)
    test delta
  intro mask target heq
  exact endpoint_from_io B F obfuscate rebuild test allowed delta hio hadmissible
    a hash mask target heq

/-- Arbitrary accepted extracted words unmask to the original integer relation;
this implication does not assume successful isolation. -/
theorem extracted_source_relation
    {r d t : Nat} (B F : Nat)
    {Obfuscated Rest : Type*} [Fintype Obfuscated] [Fintype Rest]
    (obfuscate : Code (SourceEncoding.bitLength r d B + 2) (capacity r d t B) →
      FiniteRealLaw Obfuscated)
    (execute : Obfuscated → BinaryWord (SourceEncoding.bitLength r d B) → Bool)
    (rebuild : Obfuscated → FiniteRealLaw Rest) (test : Obfuscated × Rest → Bool)
    (extract : Obfuscated × Rest → BinaryWord (SourceEncoding.bitLength r d B))
    (hcorrect : SourceIOCorrect run obfuscate execute)
    (hext : ∀ c rest, 0 < (rebuild c).weight rest → test (c, rest) = true →
      execute c (extract (c, rest)) = true)
    (a : Instance r t) (hash : IsolationOutcome (SourceEncoding.bitLength r d B))
    (mask : BinaryWord (SourceEncoding.bitLength r d B)) (out : Obfuscated × Rest)
    (hsupport : 0 < (regenerateView (obfuscate (code B F (.source a hash mask))) rebuild).weight out)
    (haccept : test out = true) :
    RingEncoding.CoefficientCoreRelation B F (matrix a) (decode B (extract out + mask)) := by
  apply sourceVerifier_sound B F (matrix a)
  have hq := joint_positive_first_weight _ rebuild out.1 out.2 hsupport
  have hr := joint_positive_conditional_weight _ rebuild out.1 out.2 hsupport
  have hex := hext out.1 out.2 hr haccept
  rw [hcorrect _ _ hq, code_run] at hex
  exact maskedSourceVerifier_sound (verify (d := d) B F a) hash mask (extract out) hex

end NuSeal.SourcePaddingCircuit
