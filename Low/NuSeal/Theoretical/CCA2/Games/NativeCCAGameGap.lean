import Theoretical.CCA2.Games.NativeCCAChallengeCoupling

/-! Concrete real/table/common CCA game gaps, with actual monitored events.
No numerical simulation or bad-event bound is assumed. This file isolates
the remaining probability obligations in the real finite experiments.
-/
namespace NuSeal.NativeCCA.GameGap
open FiniteRealLaw Interaction InteractionLazy TwoStageLazy ChallengeCoupling

variable {Seed Tape Core Tag State : Type*}
  [Fintype Seed] [DecidableEq Seed] [Fintype Tape] [Fintype Tag]
  [Nonempty Tape] [Nonempty Tag] [DecidableEq Core] [DecidableEq Tag]
  {q0 d0 q1 d1 : Nat}

noncomputable def realProbability (enc : Seed → Tape → Core) (dec : Core → Option Seed)
    (star : Seed) (branch : Bool)
    (first : Program Seed Tape Core Tag (FirstResult State) q0 d0)
    (second : State → Ciphertext Core Tag → Program Seed Tape Core Tag Bool q1 d1) : ℝ :=
  (uniform (Seed → Bundle Tape Tag)).prob fun full =>
    (runRealCCA enc dec (oracles full) star branch first second).1 = true

noncomputable def tableProbability (enc : Seed → Tape → Core) (star : Seed) (branch : Bool)
    (first : Program Seed Tape Core Tag (FirstResult State) q0 d0)
    (second : State → Ciphertext Core Tag → Program Seed Tape Core Tag Bool q1 d1) : ℝ :=
  (uniform (Seed → Bundle Tape Tag)).prob fun full =>
    (runTableCCA enc (oracles full) star branch first second).1 = true

noncomputable def commonProbability (enc : Seed → Tape → Core) (star : Seed)
    (first : Program Seed Tape Core Tag (FirstResult State) q0 d0)
    (second : State → Ciphertext Core Tag → Program Seed Tape Core Tag Bool q1 d1) : ℝ :=
  (couplingLaw (Seed := Seed) (Tape := Tape) (Tag := Tag)).prob fun pair =>
    (fixedChallengeRun enc (oracles pair.1)
      (ConcreteCollector.packet (enc star pair.2.1) pair.2.2.1) first second).1 = true

noncomputable def hitProbability (enc : Seed → Tape → Core) (star : Seed)
    (first : Program Seed Tape Core Tag (FirstResult State) q0 d0)
    (second : State → Ciphertext Core Tag → Program Seed Tape Core Tag Bool q1 d1) : ℝ :=
  (couplingLaw (Seed := Seed) (Tape := Tape) (Tag := Tag)).prob fun pair =>
    star ∈ (fixedChallengeRun enc (oracles pair.1)
      (ConcreteCollector.packet (enc star pair.2.1) pair.2.2.1) first second).2

noncomputable def badProbability (enc : Seed → Tape → Core) (dec : Core → Option Seed)
    (star : Seed) (branch : Bool)
    (first : Program Seed Tape Core Tag (FirstResult State) q0 d0)
    (second : State → Ciphertext Core Tag → Program Seed Tape Core Tag Bool q1 d1) : ℝ :=
  (uniform (Seed → Bundle Tape Tag)).prob fun full =>
    ¬ clean (monitorCCA enc dec (oracles full) star branch first second).2

theorem real_table_gap (enc : Seed → Tape → Core) (dec : Core → Option Seed)
    (star : Seed) (branch : Bool)
    (first : Program Seed Tape Core Tag (FirstResult State) q0 d0)
    (second : State → Ciphertext Core Tag → Program Seed Tape Core Tag Bool q1 d1) :
    |realProbability enc dec star branch first second - tableProbability enc star branch first second| ≤
      badProbability enc dec star branch first second := by
  apply coupled_acceptance_gap
  intro full hclean
  have hc : clean (monitorCCA enc dec (oracles full) star branch first second).2 := by
    simpa using hclean
  exact congrArg Prod.fst (two_stage_real_eq_table enc dec (oracles full) star branch first second hc)

/-- The gap is derived from the real two-stage program, actual bad flags,
and the verified challenge programming. The common game has no branch input. -/
theorem real_common_gap (enc : Seed → Tape → Core) (dec : Core → Option Seed)
    (star : Seed) (branch : Bool)
    (first : Program Seed Tape Core Tag (FirstResult State) q0 d0)
    (second : State → Ciphertext Core Tag → Program Seed Tape Core Tag Bool q1 d1) :
    |realProbability enc dec star branch first second - commonProbability enc star first second| ≤
      badProbability enc dec star branch first second + hitProbability enc star first second := by
  have h0 := real_table_gap enc dec star branch first second
  have h1 := honest_table_common_gap enc star branch first second
  have ht := abs_sub_le (realProbability enc dec star branch first second)
    (tableProbability enc star branch first second) (commonProbability enc star first second)
  exact ht.trans (add_le_add h0 h1)

/-- Exact native half-gap normalization. The two branch-specific bad-event
probabilities are averaged, while the common seed-hit term is charged once. -/
theorem cca_gap_to_actual_events (enc : Seed → Tape → Core) (dec : Core → Option Seed)
    (star : Seed)
    (first : Program Seed Tape Core Tag (FirstResult State) q0 d0)
    (second : State → Ciphertext Core Tag → Program Seed Tape Core Tag Bool q1 d1) :
    |(realProbability enc dec star true first second - realProbability enc dec star false first second)/2| ≤
      hitProbability enc star first second +
        (badProbability enc dec star false first second + badProbability enc dec star true first second)/2 := by
  have h0 := real_common_gap enc dec star false first second
  have h1 := real_common_gap enc dec star true first second
  have ht := abs_sub_le (realProbability enc dec star true first second)
    (commonProbability enc star first second) (realProbability enc dec star false first second)
  rw [abs_sub_comm (commonProbability enc star first second)] at ht
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

theorem bad_probability_le_separate (enc : Seed → Tape → Core) (dec : Core → Option Seed)
    (star : Seed) (branch : Bool)
    (first : Program Seed Tape Core Tag (FirstResult State) q0 d0)
    (second : State → Ciphertext Core Tag → Program Seed Tape Core Tag Bool q1 d1) :
    badProbability enc dec star branch first second ≤
      (uniform (Seed → Bundle Tape Tag)).prob (fun full =>
        (monitorCCA enc dec (oracles full) star branch first second).2.correctness = true) +
      (uniform (Seed → Bundle Tape Tag)).prob (fun full =>
        (monitorCCA enc dec (oracles full) star branch first second).2.hiddenTag = true) := by
  have he : (fun full : Seed → Bundle Tape Tag =>
      ¬ clean (monitorCCA enc dec (oracles full) star branch first second).2) =
      (fun full => (monitorCCA enc dec (oracles full) star branch first second).2.correctness = true ∨
        (monitorCCA enc dec (oracles full) star branch first second).2.hiddenTag = true) := by
    funext full
    simp only [clean]
    cases hc : (monitorCCA enc dec (oracles full) star branch first second).2.correctness <;>
      cases ht : (monitorCCA enc dec (oracles full) star branch first second).2.hiddenTag <;> simp
  unfold badProbability
  rw [he]
  exact RejectPath.prob_or_le _ _ _

/-- Average over an arbitrary finite context law, such as honest key samples,
the challenge seed and adversary tapes. Every oracle law remains independent
uniform after that context is fixed. No per-context advice is selected here. -/
theorem mixture_cca_gap {Context : Type*} [Fintype Context]
    (context : FiniteRealLaw Context) (enc : Context → Seed → Tape → Core)
    (dec : Context → Core → Option Seed) (star : Context → Seed)
    (first : Context → Program Seed Tape Core Tag (FirstResult State) q0 d0)
    (second : Context → State → Ciphertext Core Tag → Program Seed Tape Core Tag Bool q1 d1) :
    |(context.expect (fun ctx => realProbability (enc ctx) (dec ctx) (star ctx) true (first ctx) (second ctx)) -
      context.expect (fun ctx => realProbability (enc ctx) (dec ctx) (star ctx) false (first ctx) (second ctx)))/2| ≤
      context.expect (fun ctx => hitProbability (enc ctx) (star ctx) (first ctx) (second ctx) +
        (badProbability (enc ctx) (dec ctx) (star ctx) false (first ctx) (second ctx) +
          badProbability (enc ctx) (dec ctx) (star ctx) true (first ctx) (second ctx))/2) := by
  let p := fun branch ctx => realProbability (enc ctx) (dec ctx) (star ctx) branch (first ctx) (second ctx)
  let error := fun ctx => hitProbability (enc ctx) (star ctx) (first ctx) (second ctx) +
    (badProbability (enc ctx) (dec ctx) (star ctx) false (first ctx) (second ctx) +
      badProbability (enc ctx) (dec ctx) (star ctx) true (first ctx) (second ctx))/2
  have hp : ∀ ctx, |p true ctx - p false ctx| ≤ 2 * error ctx := by
    intro ctx
    have h := cca_gap_to_actual_events (enc ctx) (dec ctx) (star ctx) (first ctx) (second ctx)
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
    change |p true ctx - p false ctx| / 2 ≤ error ctx at h
    linarith
  have h := context.expect_abs_sub_le (p true) (p false) (fun ctx => 2 * error ctx) hp
  rw [expect_const_mul] at h
  change |(context.expect (p true) - context.expect (p false))/2| ≤ context.expect error
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

end NuSeal.NativeCCA.GameGap
