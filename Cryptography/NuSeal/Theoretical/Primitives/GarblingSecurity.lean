import Theoretical.Primitives.GarblingAlgorithms

namespace NuSeal
open FiniteRealLaw
open scoped BigOperators

namespace Garbling

variable {a : Nat} {RT K Circuit Out Code : Type*}
  [Fintype RT] [Nonempty RT] [Fintype K] [Fintype Code]

/-- The complete receiver distinguisher: all remaining garbling coins, online
iO, selected labels, and the final randomized or finite quantum-output test. -/
noncomputable def receiverTest (first : Bool → RT → K)
    (obfuscate : Program a RT K Circuit Out → FiniteRealLaw Code)
    (circuit : Circuit) (input : Fin a → Bool) (test : Test (View a RT Code)) :
    Test (Fin a → K) := fun images =>
  (receiverView first obfuscate circuit input images).bind test

/-- The explicit iO test includes the selected labels available alongside the
obfuscated code. Any fixed reproducibly prepared context is part of `test`. -/
def codeTest (labels : Labels a RT) (test : Test (View a RT Code)) : Test Code :=
  fun code => test (code, labels)

/-- Tower identity specialized to full finite tests. -/
theorem acceptance_bind {A B : Type*} [Fintype A] [Fintype B]
    (law : FiniteRealLaw A) (kernel : A → FiniteRealLaw B) (test : Test B) :
    (law.bind kernel).kernelAcceptance test =
      law.expect (fun x => (kernel x).kernelAcceptance test) := by
  simp only [kernelAcceptance_eq, expect_bind]

omit [Nonempty RT] [Fintype K] in
theorem publish_acceptance
    (obfuscate : Program a RT K Circuit Out → FiniteRealLaw Code)
    (program : Program a RT K Circuit Out) (labels : Labels a RT)
    (test : Test (View a RT Code)) :
    (publish obfuscate program labels).kernelAcceptance test =
      (obfuscate program).kernelAcceptance (codeTest labels test) := by
  simp only [publish, kernelAcceptance_eq, expect_map, codeTest]

theorem hybrid_acceptance (first : Bool → RT → K)
    (obfuscate : Program a RT K Circuit Out → FiniteRealLaw Code)
    (circuit : Circuit) (input : Fin a → Bool) (n : Nat)
    (test : Test (View a RT Code)) :
    (hybridLaw first obfuscate circuit input n).kernelAcceptance test =
      (ProductHybrid.law (uniform RT) (hiddenEncoder first n)).kernelAcceptance
        (receiverTest first obfuscate circuit input test) := by
  unfold hybridLaw receiverTest kernelAcceptance
  rw [FiniteRealLaw.bind_assoc]

omit [Fintype RT] [Nonempty RT] [Fintype K] in
theorem hidden_encoder_local (first : Bool → RT → K) (j i : Fin a) (hne : i ≠ j) :
    hiddenEncoder first j.val i = hiddenEncoder first (j.val + 1) i := by
  have hval : i.val ≠ j.val := fun h => hne (Fin.ext h)
  funext tape
  by_cases h : i.val < j.val
  · have hnext : i.val < j.val + 1 := by omega
    simp [hiddenEncoder, h, hnext]
  · have hnext : ¬ i.val < j.val + 1 := by omega
    simp [hiddenEncoder, h, hnext]

/-- All a receiver replacements follow from the accepted image-OT receiver
assumption and admission of the actual complete single-challenge wrappers.
No garbling endpoint security premise occurs. -/
theorem receiver_switch_bound (first : Bool → RT → K)
    (obfuscate : Program a RT K Circuit Out → FiniteRealLaw Code)
    (circuit : Circuit) (input : Fin a → Bool) (test : Test (View a RT Code))
    (allowed : Fin a → Test K → Prop) (rho : ℝ)
    (hreceiver : ∀ j, KernelComparison (allowed j) rho
      ((uniform RT).map (first false)) ((uniform RT).map (first true)))
    (hadmissible : ∀ j : Fin a, allowed j
      (ProductHybrid.challengeTest (uniform RT) (hiddenEncoder first j.val) j
        (receiverTest first obfuscate circuit input test))) :
    |(hybridLaw first obfuscate circuit input a).kernelAcceptance test -
      (realLaw first obfuscate circuit input).kernelAcceptance test| ≤ (a : ℝ) * rho := by
  rw [real_eq_hybrid_zero, hybrid_acceptance, hybrid_acceptance]
  have h := ProductHybrid.composition (uniform RT) (hiddenEncoder first)
    (receiverTest first obfuscate circuit input test) allowed (fun _ => rho)
    (fun j i hne => hidden_encoder_local first j i hne) ?_ hadmissible
  · simpa using h
  · intro j
    have h0 : hiddenEncoder first j.val j = first false := by
      funext tape
      simp [hiddenEncoder]
    have h1 : hiddenEncoder first (j.val + 1) j = first true := by
      funext tape
      simp [hiddenEncoder]
    rw [h0, h1]
    exact hreceiver j

omit [Fintype RT] [Nonempty RT] [Fintype K] in
/-- The switched syntactic verifier and guarded constant program have exactly
the same TOTAL behavior, including malformed inputs. -/
theorem switched_program_equivalent {Raw : Type*} [DecidableEq K]
    (first : Bool → RT → K) (evaluate : Circuit → (Fin a → Bool) → Out)
    (parse : Raw → Option (Labels a RT))
    (hseparated : ∀ r0 r1, first false r0 ≠ first true r1)
    (circuit : Circuit) (input mask : Fin a → Bool)
    (selected hidden : Selected a RT) :
    (Program.image circuit mask
      (embedImages first input selected (fun i => first true (hidden i)))).eval first evaluate parse =
    (Program.guard (evaluate circuit input) (xorMask input mask) selected).eval first evaluate parse := by
  exact switched_raw_verifier_eq parse first hseparated (evaluate circuit) input mask selected hidden

omit [Nonempty RT] [Fintype K] in
/-- One primitive iO invocation compares the two serialized, commonly padded
programs. Admission names the test with its actual selected labels. -/
theorem obfuscation_switch_bound {Raw Executable : Type*} [DecidableEq K]
    (first : Bool → RT → K) (evaluate : Circuit → (Fin a → Bool) → Out)
    (parse : Raw → Option (Labels a RT)) (capacity : Nat)
    (compiler : PaddedCompiler first evaluate parse Executable capacity)
    (obfuscate : Executable → FiniteRealLaw Code)
    (allowed : Test Code → Prop) (delta : ℝ)
    (hio : IOPrimitiveBound compiler.run compiler.size obfuscate allowed delta)
    (hseparated : ∀ r0 r1, first false r0 ≠ first true r1)
    (circuit : Circuit) (input mask : Fin a → Bool)
    (selected hidden : Selected a RT) (test : Test (View a RT Code))
    (hadmissible : allowed (codeTest (selectedLabels (xorMask input mask) selected) test)) :
    |(publish (obfuscate ∘ compiler.compile)
        (.image circuit mask (embedImages first input selected (fun i => first true (hidden i))))
        (selectedLabels (xorMask input mask) selected)).kernelAcceptance test -
      (publish (obfuscate ∘ compiler.compile)
        (.guard (evaluate circuit input) (xorMask input mask) selected)
        (selectedLabels (xorMask input mask) selected)).kernelAcceptance test| ≤ delta := by
  simp only [publish_acceptance, Function.comp_apply]
  apply hio _ _ _ _ _ hadmissible
  · rw [compiler.padded, compiler.padded]
  · rw [compiler.correct, compiler.correct]
    exact switched_program_equivalent first evaluate parse hseparated circuit input mask selected hidden

/-- Averaging the one iO step over the real classical preparation costs delta
once, regardless of the number of masks or receiver tapes. -/
theorem hybrid_guard_bound {Raw Executable : Type*} [DecidableEq K]
    (first : Bool → RT → K) (evaluate : Circuit → (Fin a → Bool) → Out)
    (parse : Raw → Option (Labels a RT)) (capacity : Nat)
    (compiler : PaddedCompiler first evaluate parse Executable capacity)
    (obfuscate : Executable → FiniteRealLaw Code)
    (allowed : Test Code → Prop) (delta : ℝ)
    (hio : IOPrimitiveBound compiler.run compiler.size obfuscate allowed delta)
    (hseparated : ∀ r0 r1, first false r0 ≠ first true r1)
    (circuit : Circuit) (input : Fin a → Bool) (test : Test (View a RT Code))
    (hadmissible : ∀ mask selected,
      allowed (codeTest (selectedLabels (xorMask input mask) selected) test)) :
    |(hybridLaw first (obfuscate ∘ compiler.compile) circuit input a).kernelAcceptance test -
      (guardedLaw (obfuscate ∘ compiler.compile) (evaluate circuit input) input).kernelAcceptance test|
      ≤ delta := by
  simp only [hybridLaw, ProductHybrid.law, receiverView, guardedLaw, acceptance_bind,
    expect_map]
  rw [← (uniform RT).iid a |>.expect_const
    ((uniform (Fin a → Bool)).expect fun mask =>
      (uniform (Selected a RT)).expect fun selected =>
        (publish (obfuscate ∘ compiler.compile)
          (.guard (evaluate circuit input) (xorMask input mask) selected)
          (selectedLabels (xorMask input mask) selected)).kernelAcceptance test)]
  apply expect_abs_sub_le_const
  intro hidden
  apply expect_abs_sub_le_const
  intro mask
  apply expect_abs_sub_le_const
  intro selected
  have hencode : ProductHybrid.vector (hiddenEncoder first a) hidden =
      fun i => first true (hidden i) := by
    funext i
    simp [ProductHybrid.vector, hiddenEncoder, i.isLt]
  rw [hencode]
  exact obfuscation_switch_bound first evaluate parse capacity compiler obfuscate allowed delta
    hio hseparated circuit input mask selected hidden test (hadmissible mask selected)

/-- The original §5 garbler's finite full-view privacy bound. The only
cryptographic premises are receiver security and equal-function, equal-size iO.
`compiler` is the explicit serialization/resource certificate, and each
admissibility premise names the complete test actually executed by a reduction. -/
theorem privacy_bound {Raw Executable : Type*} [DecidableEq K]
    (first : Bool → RT → K) (evaluate : Circuit → (Fin a → Bool) → Out)
    (parse : Raw → Option (Labels a RT)) (capacity : Nat)
    (compiler : PaddedCompiler first evaluate parse Executable capacity)
    (obfuscate : Executable → FiniteRealLaw Code)
    (allowedReceiver : Fin a → Test K → Prop) (allowedIO : Test Code → Prop)
    (rho delta : ℝ)
    (hreceiver : ∀ j, KernelComparison (allowedReceiver j) rho
      ((uniform RT).map (first false)) ((uniform RT).map (first true)))
    (hio : IOPrimitiveBound compiler.run compiler.size obfuscate allowedIO delta)
    (hseparated : ∀ r0 r1, first false r0 ≠ first true r1)
    (circuit : Circuit) (input : Fin a → Bool) (test : Test (View a RT Code))
    (hreceiverTest : ∀ j : Fin a, allowedReceiver j
      (ProductHybrid.challengeTest (uniform RT) (hiddenEncoder first j.val) j
        (receiverTest first (obfuscate ∘ compiler.compile) circuit input test)))
    (hioTest : ∀ mask selected,
      allowedIO (codeTest (selectedLabels (xorMask input mask) selected) test)) :
    |(realLaw first (obfuscate ∘ compiler.compile) circuit input).kernelAcceptance test -
      (simulatorLaw (obfuscate ∘ compiler.compile) (evaluate circuit input)).kernelAcceptance test|
      ≤ (a : ℝ) * rho + delta := by
  have hreceiverStep := receiver_switch_bound first (obfuscate ∘ compiler.compile)
    circuit input test allowedReceiver rho hreceiver hreceiverTest
  have hioStep := hybrid_guard_bound first evaluate parse capacity compiler obfuscate
    allowedIO delta hio hseparated circuit input test hioTest
  rw [guarded_eq_simulator] at hioStep
  calc
    _ ≤ |(realLaw first (obfuscate ∘ compiler.compile) circuit input).kernelAcceptance test -
        (hybridLaw first (obfuscate ∘ compiler.compile) circuit input a).kernelAcceptance test| +
        |(hybridLaw first (obfuscate ∘ compiler.compile) circuit input a).kernelAcceptance test -
        (simulatorLaw (obfuscate ∘ compiler.compile) (evaluate circuit input)).kernelAcceptance test| :=
      abs_sub_le _ _ _
    _ ≤ (a : ℝ) * rho + delta :=
      add_le_add (by simpa only [abs_sub_comm] using hreceiverStep) hioStep

/-- Fully primitive form: exact OT correctness and strong sender security
rhoSender<1 derive the image-support separation used by `privacy_bound`.
There is no independent garbling assumption and no support-disjointness axiom. -/
theorem privacy_from_ot {ST Response Raw Executable : Type*}
    [Fintype ST] [Nonempty ST] [Fintype Response] [DecidableEq K]
    (ot : TwoMessageOT RT ST K Response)
    (evaluate : Circuit → (Fin a → Bool) → Out)
    (parse : Raw → Option (Labels a RT)) (capacity : Nat)
    (compiler : PaddedCompiler ot.first evaluate parse Executable capacity)
    (obfuscate : Executable → FiniteRealLaw Code)
    (allowedSender : (Response → Bool) → Prop)
    (allowedReceiver : Fin a → Test K → Prop) (allowedIO : Test Code → Prop)
    (rhoSender rhoReceiver delta : ℝ)
    (hsender : ot.SenderBound allowedSender rhoSender) (hrhoSender : rhoSender < 1)
    (hdecoder : ∀ choice receiver, allowedSender (ot.decode choice receiver))
    (hreceiver : ∀ j, KernelComparison (allowedReceiver j) rhoReceiver
      ((uniform RT).map (ot.first false)) ((uniform RT).map (ot.first true)))
    (hio : IOPrimitiveBound compiler.run compiler.size obfuscate allowedIO delta)
    (circuit : Circuit) (input : Fin a → Bool) (test : Test (View a RT Code))
    (hreceiverTest : ∀ j : Fin a, allowedReceiver j
      (ProductHybrid.challengeTest (uniform RT) (hiddenEncoder ot.first j.val) j
        (receiverTest ot.first (obfuscate ∘ compiler.compile) circuit input test)))
    (hioTest : ∀ mask selected,
      allowedIO (codeTest (selectedLabels (xorMask input mask) selected) test)) :
    |(realLaw ot.first (obfuscate ∘ compiler.compile) circuit input).kernelAcceptance test -
      (simulatorLaw (obfuscate ∘ compiler.compile) (evaluate circuit input)).kernelAcceptance test|
      ≤ (a : ℝ) * rhoReceiver + delta := by
  exact privacy_bound ot.first evaluate parse capacity compiler obfuscate
    allowedReceiver allowedIO rhoReceiver delta hreceiver hio
    (ot.first_messages_separated allowedSender rhoSender hsender hrhoSender hdecoder)
    circuit input test hreceiverTest hioTest

omit [Fintype RT] [Nonempty RT] [Fintype K] in
/-- Every honest tape and every supported obfuscator output evaluates exactly
correctly. No label-collision exceptional event or asymptotic qualification is
needed for functionality. Raw-label serialization must satisfy its explicit
parser round-trip certificate. -/
theorem honest_obfuscated_correct {Raw Executable : Type*} [DecidableEq K]
    (first : Bool → RT → K) (evaluate : Circuit → (Fin a → Bool) → Out)
    (parse : Raw → Option (Labels a RT)) (encodeLabels : Labels a RT → Raw)
    (hparse : ∀ labels, parse (encodeLabels labels) = some labels) (capacity : Nat)
    (compiler : PaddedCompiler first evaluate parse Executable capacity)
    (obfuscate : Executable → FiniteRealLaw Code) (execute : Code → Raw → Option Out)
    (hcorrect : IOPrimitiveCorrect compiler.run obfuscate execute)
    (circuit : Circuit) (input mask : Fin a → Bool) (tapes : Tapes a RT) (code : Code)
    (hsupport : 0 < (obfuscate (compiler.compile
      (.image circuit mask (honestImages first tapes)))).weight code) :
    execute code (encodeLabels (honestLabels input mask tapes)) = some (evaluate circuit input) := by
  rw [hcorrect _ code hsupport, compiler.correct]
  simp only [Program.eval, parseAndRun, hparse, Option.bind_some]
  exact honest_verifier_correct first (evaluate circuit) input mask tapes

end Garbling
end NuSeal
