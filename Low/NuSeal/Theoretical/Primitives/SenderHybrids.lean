import Theoretical.Transfer.CryptographicKernels
import Theoretical.Primitives.OTSupport

namespace NuSeal
open FiniteRealLaw
open scoped BigOperators

namespace TwoMessageOT

variable {RT ST K V : Type*} [Fintype ST] [Nonempty ST] [Fintype V]

/-- The accepted strong sender property for finite randomized/quantum tests.
The effective slot is chosen before every payload and every test quantifier. -/
def SenderKernelBound (ot : TwoMessageOT RT ST K V)
    (allowed : Test V → Prop) (rho : ℝ) : Prop :=
  ∀ k, ∃ choice : Bool, ∀ payload payload' : Bool → Bool,
    payload choice = payload' choice →
      KernelComparison allowed rho (ot.senderLaw k payload) (ot.senderLaw k payload')

/-- One choice per first message, reused across all label bits, future contexts,
queries, and final tests. No algorithm is required to compute these choices. -/
theorem exists_common_sender_kernel_choices {length : Nat}
    (ot : TwoMessageOT RT ST K V) (allowed : Test V → Prop) (rho : ℝ)
    (hprimitive : ot.SenderKernelBound allowed rho) (keys : Fin length → K) :
    ∃ choices : Fin length → Bool, ∀ i, ∀ payload payload' : Bool → Bool,
      payload (choices i) = payload' (choices i) →
      KernelComparison allowed rho (ot.senderLaw (keys i) payload)
        (ot.senderLaw (keys i) payload') := by
  classical
  choose choices hchoices using (fun i => hprimitive (keys i))
  exact ⟨choices, hchoices⟩

/-- Restricting the kernel interface to embedded deterministic tests recovers
the earlier deterministic sender interface with the identical selector order. -/
theorem SenderKernelBound.to_deterministic (ot : TwoMessageOT RT ST K V)
    (allowed : Test V → Prop) (rho : ℝ) (h : ot.SenderKernelBound allowed rho) :
    ot.SenderBound (fun test => allowed (fun v => pure (test v))) rho := by
  intro k
  obtain ⟨choice, hchoice⟩ := h k
  refine ⟨choice, ?_⟩
  intro p p' hp test ht
  have hs := hchoice p p' hp (fun v => pure (test v)) ht
  simpa only [deterministic_kernelAcceptance] using hs

end TwoMessageOT

namespace SenderHybrids

/-- A context can contain the complete garbling coins and labels. `publish`
retains exactly the public correlated fields; the sender tapes are fresh.
`keyOf` reuses one fixed first message for every bit of the corresponding label. -/
structure Experiment (keysCount calls : Nat) (Context Pub RT ST K V : Type*)
    [Fintype Context] [Fintype Pub] [Fintype ST] [Nonempty ST] [Fintype V] where
  ot : TwoMessageOT RT ST K V
  context : FiniteRealLaw Context
  publish : Context → Pub
  keys : Fin keysCount → K
  keyOf : Fin calls → Fin keysCount
  payload : Context → Fin calls → Bool → Bool

namespace Experiment

variable {keysCount calls : Nat} {Context Pub RT ST K V : Type*}
  [Fintype Context] [Fintype Pub] [Fintype ST] [Nonempty ST] [Fintype V]

/-- Duplicating the common effective slot changes only hidden payload bits. -/
def hybridPayload (E : Experiment keysCount calls Context Pub RT ST K V)
    (choices : Fin keysCount → Bool) (stage : Nat) (c : Context) (i : Fin calls) : Bool → Bool :=
  if i.val < stage then (fun _ => E.payload c i (choices (E.keyOf i))) else E.payload c i

def encode (E : Experiment keysCount calls Context Pub RT ST K V)
    (choices : Fin keysCount → Bool) (stage : Nat) (c : Context) : Fin calls → ST → V :=
  fun i => E.ot.send (E.keys (E.keyOf i)) (E.hybridPayload choices stage c i)

/-- Actual sender-product hybrid, including all public context correlations. -/
noncomputable def hybridLaw (E : Experiment keysCount calls Context Pub RT ST K V)
    (choices : Fin keysCount → Bool) (stage : Nat) :
    FiniteRealLaw (Pub × (Fin calls → V)) :=
  E.context.bind (fun c => (ProductHybrid.law (uniform ST) (E.encode choices stage c)).map
    (fun responses => (E.publish c, responses)))

noncomputable def realLaw (E : Experiment keysCount calls Context Pub RT ST K V) :
    FiniteRealLaw (Pub × (Fin calls → V)) :=
  (E.context.joint (fun _ => (uniform ST).iid calls)).map (fun ct =>
    (E.publish ct.1, fun i => E.ot.send (E.keys (E.keyOf i)) (E.payload ct.1 i) (ct.2 i)))

noncomputable def duplicatedLaw (E : Experiment keysCount calls Context Pub RT ST K V)
    (choices : Fin keysCount → Bool) : FiniteRealLaw (Pub × (Fin calls → V)) :=
  (E.context.joint (fun _ => (uniform ST).iid calls)).map (fun ct =>
    (E.publish ct.1, fun i => E.ot.send (E.keys (E.keyOf i))
      (fun _ => E.payload ct.1 i (choices (E.keyOf i))) (ct.2 i)))

@[simp] theorem hybridLaw_zero (E : Experiment keysCount calls Context Pub RT ST K V)
    (choices : Fin keysCount → Bool) : E.hybridLaw choices 0 = E.realLaw := by
  apply eq_of_expect_eq
  intro f
  simp only [hybridLaw, realLaw, expect_bind, expect_map, expect_joint, ProductHybrid.law]
  rfl

@[simp] theorem hybridLaw_finish (E : Experiment keysCount calls Context Pub RT ST K V)
    (choices : Fin keysCount → Bool) : E.hybridLaw choices calls = E.duplicatedLaw choices := by
  apply eq_of_expect_eq
  intro f
  simp only [hybridLaw, duplicatedLaw, expect_bind, expect_map, expect_joint, ProductHybrid.law]
  apply E.context.expect_congr
  intro c
  apply ((uniform ST).iid calls).expect_congr
  intro tapes
  apply congrArg (fun responses => f (E.publish c, responses))
  funext i
  simp [ProductHybrid.vector, encode, hybridPayload]

theorem encode_consecutive_off (E : Experiment keysCount calls Context Pub RT ST K V)
    (choices : Fin keysCount → Bool) (c : Context) (j i : Fin calls) (h : i ≠ j) :
    E.encode choices j.val c i = E.encode choices (j.val + 1) c i := by
  have hij : i.val ≠ j.val := fun heq => h (Fin.ext heq)
  have hlt : (i.val < j.val) = (i.val < j.val + 1) := propext (by omega)
  simp only [encode, hybridPayload, hlt]

/-- All surrounding sender calls, public context and the full final test are
inside this primitive distinguisher. Its resource bound is a separate proof. -/
noncomputable def challengeTest (E : Experiment keysCount calls Context Pub RT ST K V)
    (choices : Fin keysCount → Bool) (c : Context) (j : Fin calls)
    (test : Test (Pub × (Fin calls → V))) : Test V :=
  ProductHybrid.challengeTest (uniform ST) (E.encode choices j.val c) j
    (fun responses => test (E.publish c, responses))

/-- Fixed common choices plus primitive comparisons give the complete sender
loss, including averaging over the actual dependent garbling context. -/
theorem sender_bound (E : Experiment keysCount calls Context Pub RT ST K V)
    (choices : Fin keysCount → Bool) (test : Test (Pub × (Fin calls → V)))
    (allowed : Test V → Prop) (rho : ℝ)
    (hchoices : ∀ key, ∀ p p' : Bool → Bool, p (choices key) = p' (choices key) →
      KernelComparison allowed rho (E.ot.senderLaw (E.keys key) p)
        (E.ot.senderLaw (E.keys key) p'))
    (hadmissible : ∀ c j, allowed (E.challengeTest choices c j test)) :
    |E.realLaw.kernelAcceptance test - (E.duplicatedLaw choices).kernelAcceptance test| ≤
      (calls : ℝ) * rho := by
  have hpoint : ∀ c : Context,
      |(ProductHybrid.law (uniform ST) (E.encode choices calls c)).kernelAcceptance
          (fun responses => test (E.publish c, responses)) -
        (ProductHybrid.law (uniform ST) (E.encode choices 0 c)).kernelAcceptance
          (fun responses => test (E.publish c, responses))| ≤ (calls : ℝ) * rho := by
    intro c
    have hs := ProductHybrid.composition (uniform ST) (fun stage => E.encode choices stage c)
      (fun responses => test (E.publish c, responses)) (fun _ => allowed) (fun _ => rho)
      (E.encode_consecutive_off choices c) (fun j => ?_) (hadmissible c)
    · simpa using hs
    · change KernelComparison allowed rho
        (E.ot.senderLaw (E.keys (E.keyOf j)) (E.hybridPayload choices j.val c j))
        (E.ot.senderLaw (E.keys (E.keyOf j)) (E.hybridPayload choices (j.val + 1) c j))
      apply hchoices
      simp [hybridPayload]
  have hm := E.context.expect_abs_sub_le_const
    (fun c => (ProductHybrid.law (uniform ST) (E.encode choices calls c)).kernelAcceptance
      (fun responses => test (E.publish c, responses)))
    (fun c => (ProductHybrid.law (uniform ST) (E.encode choices 0 c)).kernelAcceptance
      (fun responses => test (E.publish c, responses))) ((calls : ℝ) * rho) hpoint
  have hexpand : ∀ stage,
      (E.hybridLaw choices stage).kernelAcceptance test = E.context.expect (fun c =>
        (ProductHybrid.law (uniform ST) (E.encode choices stage c)).kernelAcceptance
          (fun responses => test (E.publish c, responses))) := by
    intro stage
    simp only [hybridLaw, kernelAcceptance_eq, expect_bind, expect_map]
  rw [← hexpand calls, ← hexpand 0, hybridLaw_finish, hybridLaw_zero] at hm
  simpa only [abs_sub_comm] using hm

/-- With one bit-OT call for each key and label-bit pair, the sender loss is
exactly the advertised `keysCount * labelBits * rho` finite budget. -/
theorem bitwise_sender_bound {labelBits : Nat}
    (E : Experiment keysCount (keysCount * labelBits) Context Pub RT ST K V)
    (choices : Fin keysCount → Bool)
    (test : Test (Pub × (Fin (keysCount * labelBits) → V)))
    (allowed : Test V → Prop) (rho : ℝ)
    (hchoices : ∀ key, ∀ p p' : Bool → Bool, p (choices key) = p' (choices key) →
      KernelComparison allowed rho (E.ot.senderLaw (E.keys key) p)
        (E.ot.senderLaw (E.keys key) p'))
    (hadmissible : ∀ c j, allowed (E.challengeTest choices c j test)) :
    |E.realLaw.kernelAcceptance test - (E.duplicatedLaw choices).kernelAcceptance test| ≤
      (keysCount : ℝ) * (labelBits : ℝ) * rho := by
  simpa only [Nat.cast_mul] using E.sender_bound choices test allowed rho hchoices hadmissible

/-- The selector is obtained from the accepted primitive, before seeing any
context or test. Admissibility must hold for its full wrappers. -/
theorem exists_sender_bound (E : Experiment keysCount calls Context Pub RT ST K V)
    (allowed : Test V → Prop) (rho : ℝ) (hprimitive : E.ot.SenderKernelBound allowed rho) :
    ∃ choices : Fin keysCount → Bool, ∀ test : Test (Pub × (Fin calls → V)),
      (∀ c j, allowed (E.challengeTest choices c j test)) →
        |E.realLaw.kernelAcceptance test - (E.duplicatedLaw choices).kernelAcceptance test| ≤
          (calls : ℝ) * rho := by
  obtain ⟨choices, hchoices⟩ := E.ot.exists_common_sender_kernel_choices allowed rho hprimitive E.keys
  exact ⟨choices, fun test hadmissible => E.sender_bound choices test allowed rho hchoices hadmissible⟩

end Experiment
end SenderHybrids
end NuSeal
