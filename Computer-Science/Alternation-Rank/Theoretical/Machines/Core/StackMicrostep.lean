import Theoretical.Machines.Core.StackMicrostepModel

namespace NPOracle.StackMicrostep

open Turing NondeterministicTime

variable {K Λ σ Choice : Type} {Γ : K → Type} [DecidableEq K]

@[simp] theorem collapse_ofTM2 (s : TM2.Cfg Γ Λ σ) : (State.ofTM2 s).collapse = s := by
  cases s
  rfl

/-- Execute each primitive tape operation separately, including the
final goto or halt, with no extra nondeterministic choices in the body. -/
theorem execute_statement (program : Program Γ Λ σ Choice) (code : TM2.Stmt Γ Λ σ)
    (r : σ) (tapes : Stacks Γ) :
    ∃ steps ≤ statementClock code, Run (transition program) (State.pending code r tapes) steps
      (State.ofTM2 (TM2.stepAux code r tapes)) := by
  induction code generalizing r tapes with
  | push k f next ih =>
    obtain ⟨s, bound, run⟩ := ih r (Function.update tapes k (f r :: tapes k))
    exact ⟨s + 1, Nat.succ_le_succ bound, .step none rfl run⟩
  | peek k f next ih =>
    obtain ⟨s, bound, run⟩ := ih (f r (tapes k).head?) tapes
    exact ⟨s + 1, Nat.succ_le_succ bound, .step none rfl run⟩
  | pop k f next ih =>
    obtain ⟨s, bound, run⟩ := ih (f r (tapes k).head?) (Function.update tapes k (tapes k).tail)
    exact ⟨s + 1, Nat.succ_le_succ bound, .step none rfl run⟩
  | load f next ih =>
    obtain ⟨s, bound, run⟩ := ih (f r) tapes
    exact ⟨s + 1, Nat.succ_le_succ bound, .step none rfl run⟩
  | branch f yes no ihYes ihNo =>
    cases h : f r
    · obtain ⟨s, bound, run⟩ := ihNo r tapes
      refine ⟨s + 1, Nat.succ_le_succ (bound.trans (le_max_right _ _)), ?_⟩
      simp only [TM2.stepAux, h, Bool.cond_false]
      refine .step none (b := State.pending no r tapes) ?_ run
      simp [transition, plan, State.pending, StackAction.apply, h]
    · obtain ⟨s, bound, run⟩ := ihYes r tapes
      refine ⟨s + 1, Nat.succ_le_succ (bound.trans (le_max_left _ _)), ?_⟩
      simp only [TM2.stepAux, h, Bool.cond_true]
      refine .step none (b := State.pending yes r tapes) ?_ run
      simp [transition, plan, State.pending, StackAction.apply, h]
  | goto f => exact ⟨1, le_rfl, .step none rfl (.refl _)⟩
  | halt => exact ⟨1, le_rfl, .step none rfl (.refl _)⟩

theorem run_one_instruction (program : Program Γ Λ σ Choice) (choice : Choice)
    (label : Λ) (r : σ) (tapes : Stacks Γ) :
    ∃ steps ≤ statementClock (program choice label) + 1,
      Run (transition program) (State.ofTM2 ⟨some label, r, tapes⟩) steps
        (State.ofTM2 (TM2.stepAux (program choice label) r tapes)) := by
  obtain ⟨s, bound, run⟩ := execute_statement program (program choice label) r tapes
  exact ⟨s + 1, Nat.succ_le_succ bound, .step (some choice) rfl run⟩

theorem advance_collapse (program : Program Γ Λ σ Choice) (choice : Option Choice)
    {a b : State Γ Λ σ} (h : transition program choice a = some b) :
    a.collapse = b.collapse ∨ ∃ c, TM2.step (program c) a.collapse = some b.collapse := by
  obtain ⟨⟨phase, r⟩, tapes⟩ := a
  cases phase with
  | ready label =>
    cases label with
    | none =>
      change some ⟨⟨.ready none, r⟩, tapes⟩ = some b at h
      cases h
      exact Or.inl rfl
    | some label =>
      cases choice with
      | none => cases h
      | some c =>
        change some (State.pending (program c label) r tapes) = some b at h
        cases h
        exact Or.inr ⟨c, rfl⟩
  | execute s =>
    left
    cases s with
    | push k f next | peek k f next | pop k f next | load f next | goto f | halt =>
      simp only [transition, plan, Option.map_some, Option.some.injEq] at h
      subst b
      rfl
    | branch f yes no =>
      cases hb : f r <;>
        simp [transition, plan, StackAction.apply, hb] at h <;>
        subst b <;> simp [State.collapse, TM2.stepAux, hb]

/-- Removing the atomic implementation steps and terminal stays gives a
genuine nondeterministic TM₂ run. -/
theorem collapse_run (program : Program Γ Λ σ Choice) {a b : State Γ Λ σ} {time : Nat}
    (run : Run (transition program) a time b) :
    ∃ ticks ≤ time, Run (fun c => TM2.step (program c)) a.collapse ticks b.collapse := by
  induction run with
  | refl a => exact ⟨0, le_rfl, .refl _⟩
  | step choice move tail ih =>
    obtain ⟨t, bound, remaining⟩ := ih
    rcases advance_collapse program choice move with eq | ⟨c, realizes⟩
    · exact ⟨t, bound.trans (Nat.le_succ _), eq.symm ▸ remaining⟩
    · exact ⟨t + 1, Nat.succ_le_succ bound, .step c realizes remaining⟩

end NPOracle.StackMicrostep
