import Theoretical.Machines.Core.ClockedTM2Input

namespace NPOracle.ClockedTM2Budget.Input

open Turing NondeterministicTime
open Machine (UniformRun)

variable {K Λ σ Choice : Type} {Γ : K → Type} [DecidableEq K]
variable {program : Choice → Λ → TM2.Stmt Γ Λ σ} {input : K} {letter : Bool → Γ input} {main : Λ}


private noncomputable def viaStage (c : Machine.Cfg Γ Λ σ) : Cfg (Γ := Γ) (Λ := Λ) (σ := σ) :=
  StackPhaseLink.image stage (fun _ => []) c

private noncomputable def finished (c : Machine.Cfg Γ Λ σ) : Cfg (Γ := Γ) (Λ := Λ) (σ := σ) :=
  ⟨none, c.var, (viaStage c).stk⟩

private theorem wrapped_step (choice : Option Choice) {a b : Machine.Cfg Γ Λ σ}
    (move : Machine.step program choice a = some b) :
    step program input letter main choice (viaStage a) = some (viaStage b) :=
  StackPhaseLink.embed_step stage (by intro a b eq; exact Sum.inr.inj eq) (fun _ => rfl) (fun _ => [])
    (Machine.instructions program choice) (instructions program input letter main choice) (fun _ => rfl) move

private theorem wrapped_finish (choice : Option Choice) (c : Machine.Cfg Γ Λ σ) (stop : c.l = none) :
    step program input letter main choice (viaStage c) = some (finished c) := by
  simp [viaStage, finished, StackPhaseLink.image, step, instructions, stage, TM2.step, TM2.stepAux, stop]

private theorem frozen_step (choice : Option Choice) (c : Cfg (Γ := Γ) (Λ := Λ) (σ := σ)) (stop : c.l = none) :
    step program input letter main choice c = none := by
  obtain ⟨l, _, _⟩ := c
  cases stop
  rfl

private theorem frozen_run {a b : Cfg (Γ := Γ) (Λ := Λ) (σ := σ)} {time : Nat}
    (run : Run (step program input letter main) a time b) (stop : a.l = none) : a = b := by
  cases run with
  | refl => rfl
  | step choice move tail =>
    have h := frozen_step (program := program) (input := input) (letter := letter) (main := main) choice a stop
    rw [move] at h
    cases h

private theorem wrapped_run {a b : Machine.Cfg Γ Λ σ} {time : Nat} (run : Run (Machine.step program) a time b) :
    Run (step program input letter main) (viaStage a) time (viaStage b) := by
  induction run with
  | refl a => exact .refl _
  | step choice move tail ih => exact .step choice (wrapped_step choice move) ih

private theorem project_run {time : Nat} {a : Machine.Cfg Γ Λ σ} {b : Cfg (Γ := Γ) (Λ := Λ) (σ := σ)}
    (run : Run (step program input letter main) (viaStage a) time b) (stop : b.l = none) :
    ∃ c ticks, Run (Machine.step program) a ticks c ∧ c.l = none ∧ b = finished c := by
  induction time generalizing a b with
  | zero =>
    cases run
    have started : (viaStage a).l.isSome = true := rfl
    rw [stop] at started
    cases started
  | succ time ih =>
    cases run with
    | @step _ next _ _ choice move rest =>
      cases live : a.l with
      | none =>
        have landed := (Option.some.inj (move.symm.trans (wrapped_finish choice a live)))
        subst next
        exact ⟨a, 0, .refl _, live, (frozen_run rest rfl).symm⟩
      | some l =>
        let after := TM2.stepAux (Machine.instructions program choice l) a.var a.stk
        have source : Machine.step program choice a = some after := by
          unfold Machine.step
          cases a
          simp only [TM2.step] at live ⊢
          rw [live]
        have exact_next := Option.some.inj (move.symm.trans (wrapped_step choice source))
        subst next
        obtain ⟨c, ticks, loop, halt, eq⟩ := ih rest stop
        exact ⟨c, ticks + 1, .step choice source loop, halt, eq⟩

private theorem parsed (r : σ) (exponent : Nat) (data suffix : List Bool) :
    UniformRun (step program input letter main)
      (config .seed r { raw := inputFrame exponent data suffix } (fun _ => []) [])
      (exponent + 3 * data.length + suffix.length + 6)
      (viaStage (Machine.ready (baseStart input letter main r data) (fuelWord exponent))) := by
  have ready_eq : viaStage (Machine.ready (baseStart input letter main r data) (fuelWord exponent)) =
      config (.run (.borrow main)) r {} (Function.update (fun _ => []) input (data.map letter)) (fuelWord exponent) := by
    unfold viaStage StackPhaseLink.image
    congr 1
    apply StackPhaseLink.place_agrees stage (by intro a b h; exact Sum.inr.inj h)
    · intro k
      rfl
    · intro k outside
      cases k with
      | inl s => cases s <;> rfl
      | inr s => exact False.elim (outside ⟨s, rfl⟩)
  rw [ready_eq]
  exact parse_input_frame r exponent data suffix

/-- A physical run on the initialized frame can only accept through a
genuine original computation whose length does not exceed the stated
binary clock. -/
theorem frame_acceptance_sound (r : σ) (exponent : Nat) (data suffix : List Bool)
    {c : Cfg (Γ := Γ) (Λ := Λ) (σ := σ)} {time : Nat}
    (run : Run (step program input letter main)
      (config .seed r { raw := inputFrame exponent data suffix } (fun _ => []) []) time c)
    (halt : c.l = none) (valid : c.var.rejected = false) :
    ∃ final ticks, Run (fun a => TM2.step (program a)) (baseStart input letter main r data) ticks final ∧
      ticks ≤ 2 ^ exponent ∧ final.l = none ∧ final.var = c.var.base := by
  obtain ⟨t, _, source⟩ := Machine.UniformRun.drop_prefix
    (parsed (program := program) (input := input) (letter := letter) (main := main) r exponent data suffix)
    run (fun choice => frozen_step choice c halt)
  obtain ⟨last, _, actual, stops, final⟩ := project_run source halt
  have validLast : last.var.rejected = false := by simpa only [final, finished] using valid
  obtain ⟨b, ticks, fuelRun, endState, lastEq⟩ :=
    Machine.realized_sound program ⟨baseStart input letter main r data, fuelWord exponent⟩ actual stops validLast
  obtain ⟨original, spent, _⟩ := run_projects fuelRun
  refine ⟨b.state, ticks, original, ?_, endState, ?_⟩
  · change BinaryWord.littleValue b.fuel + ticks = BinaryWord.littleValue (fuelWord exponent) at spent
    rw [fuel_word_value] at spent
    omega
  · rw [final, lastEq]
    rfl

/-- A genuine execution within the input clock lifts to the physical
machine. The bound counts setup, one full countdown per original
transition, and the final stop. -/
theorem frame_acceptance_complete (r : σ) (exponent : Nat) (data suffix : List Bool)
    {final : TM2.Cfg Γ Λ σ} {ticks : Nat}
    (run : Run (fun a => TM2.step (program a)) (baseStart input letter main r data) ticks final)
    (le : ticks ≤ 2 ^ exponent) (halt : final.l = none) :
    ∃ c time, Run (step program input letter main)
      (config .seed r { raw := inputFrame exponent data suffix } (fun _ => []) []) time c ∧
      time ≤ exponent + 3 * data.length + suffix.length + 7 + ticks * Machine.finishCost (exponent + 1) ∧
      c.l = none ∧ c.var.rejected = false ∧ c.var.base = final.var := by
  obtain ⟨fuel, fuelRun⟩ := run_lifts run (fuelWord exponent) (by rwa [fuel_word_value])
  obtain ⟨time, bound, actual⟩ := Machine.realize_guarded_run program fuelRun
  let last := Machine.ready final fuel
  have stops : last.l = none := by simp [last, Machine.ready, Machine.config, halt]
  have setup := (parsed (program := program) (input := input) (letter := letter) (main := main) r exponent data suffix).to_run none
  have before := Machine.append_run setup (wrapped_run actual)
  have finish : Run (step program input letter main) (viaStage last) 1 (finished last) :=
    .step none (wrapped_finish none last stops) (.refl _)
  refine ⟨finished last, _, Machine.append_run before finish, ?_, rfl, rfl, rfl⟩
  change time ≤ ticks * Machine.finishCost (fuelWord exponent).length at bound
  simp only [fuelWord, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.zero_add] at bound
  omega

end NPOracle.ClockedTM2Budget.Input
