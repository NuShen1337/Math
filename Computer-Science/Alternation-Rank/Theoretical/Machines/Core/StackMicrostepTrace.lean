import Theoretical.Machines.Core.StackMicrostepTableauModel
import Theoretical.Machines.Core.StackMicrostepRun

namespace NPOracle.StackMicrostep

open NondeterministicTime

variable {K Λ σ Choice : Type} {Γ : K → Type} [DecidableEq K]
variable {program : Program Γ Λ σ Choice} {time n : Nat}

theorem action_stack_growth (action : StackAction Γ) (tapes : Stacks Γ) (limit : Nat)
    (small : ∀ k, (tapes k).length ≤ limit) :
    ∀ k, (action.apply tapes k).length ≤ limit + 1 := by
  intro i
  cases action with
  | keep => exact (small i).trans (Nat.le_succ _)
  | push k b =>
    by_cases same : i = k
    · subst i
      simpa only [StackAction.apply, Function.update_self, List.length_cons] using Nat.succ_le_succ (small k)
    · simpa only [StackAction.apply, Function.update_of_ne same] using (small i).trans (Nat.le_succ _)
  | pop k =>
    by_cases same : i = k
    · subst i
      have shorter : (tapes k).tail.length ≤ (tapes k).length := by cases tapes k <;> simp
      simpa only [StackAction.apply, Function.update_self] using (shorter.trans (small k)).trans (Nat.le_succ _)
    · simpa only [StackAction.apply, Function.update_of_ne same] using (small i).trans (Nat.le_succ _)

theorem step_stack_growth {s t : State Γ Λ σ} {choice : Option Choice}
    (move : transition program choice s = some t) (limit : Nat) (small : ∀ k, (s.tapes k).length ≤ limit) :
    ∀ k, (t.tapes k).length ≤ limit + 1 := by
  unfold transition at move
  cases planEq : plan program choice s.control (fun k => (s.tapes k).head?) with
  | none => simp [planEq] at move
  | some planned =>
    obtain ⟨q, action⟩ := planned
    simp only [planEq, Option.map_some, Option.some.injEq] at move
    subst t
    exact action_stack_growth action _ limit small

/-- A counted run has a row-by-row trace, and each microstep adds at
most one cell to the longest stack. -/
theorem trace_of_run {s t : State Γ Λ σ} (run : Run (transition program) s time t)
    (limit : Nat) (initial : ∀ k, (s.tapes k).length ≤ limit) :
    ∃ states : Fin (time + 1) → State Γ Λ σ,
      states 0 = s ∧ states (Fin.last time) = t ∧
      (∀ j k, ((states j).tapes k).length ≤ limit + j.val) ∧
      ∀ i j : Fin (time + 1), i.val + 1 = j.val →
        ∃ choice, transition program choice (states i) = some (states j) := by
  induction run generalizing limit with
  | refl s =>
    refine ⟨fun _ => s, rfl, rfl, fun j k => (initial k).trans (Nat.le_add_right _ _), ?_⟩
    intro i j h
    exact False.elim (by have := j.isLt; omega)
  | @step a b c ticks choice move tail ih =>
    obtain ⟨rest, first, last, growth, edges⟩ := ih (limit + 1) (step_stack_growth move limit initial)
    refine ⟨Fin.cons a rest, Fin.cons_zero _ _, ?_, ?_, ?_⟩
    · change Fin.cons (α := fun _ => State Γ Λ σ) a rest (Fin.last ticks).succ = _
      rw [Fin.cons_succ, last]
    · intro i k
      cases i using Fin.cases with
      | zero => simpa using initial k
      | succ i => simpa only [Fin.cons_succ, Fin.val_succ, Nat.add_right_comm, Nat.add_assoc] using growth i k
    · intro i j next
      cases i using Fin.cases with
      | zero =>
        have eq : j = (0 : Fin (ticks + 1)).succ := Fin.ext (by simpa using next.symm)
        subst j
        exact ⟨choice, by simpa only [Fin.cons_zero, Fin.cons_succ, first] using move⟩
      | succ i =>
        cases j using Fin.cases with
        | zero => exact False.elim (by simp only [Fin.val_zero, Fin.val_succ] at next; omega)
        | succ j =>
          simp only [Fin.val_succ] at next
          simpa only [Fin.cons_succ] using edges i j (by omega)

theorem run_of_trace {states : Fin (time + 1) → State Γ Λ σ} (trace : FittedTrace program n states) :
    Run (transition program) (states 0) time (states (Fin.last time)) := by
  induction time with
  | zero => exact .refl _
  | succ ticks ih =>
    obtain ⟨c, h⟩ := trace.transitions 0 (Fin.succ 0) rfl
    have tail : FittedTrace program n (fun i : Fin (ticks + 1) => states i.succ) :=
      ⟨fun i => trace.fits i.succ, fun i j adj => trace.transitions i.succ j.succ (by simp; omega)⟩
    exact .step c h (ih tail)

/-- Fill out the clock on a halted row without charging extra stack
space. Size is controlled by the executed portion of the run. -/
theorem pad_trace {states : Fin (time + 1) → State Γ Λ σ} (trace : FittedTrace program n states)
    {padded : Nat} (bound : time ≤ padded)
    (stay : transition program none (states (Fin.last time)) = some (states (Fin.last time))) :
    ∃ view : Fin (padded + 1) → State Γ Λ σ,
      FittedTrace program n view ∧ view 0 = states 0 ∧ view (Fin.last padded) = states (Fin.last time) := by
  let clip (i : Fin (padded + 1)) : Fin (time + 1) :=
    ⟨min i.val time, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  have last (i : Fin (padded + 1)) (h : time ≤ i.val) : clip i = Fin.last time :=
    Fin.ext (Nat.min_eq_right h)
  refine ⟨states ∘ clip, ⟨fun i => trace.fits (clip i), ?_⟩,
    congrArg states (Fin.ext (Nat.zero_min _)), congrArg states (last _ bound)⟩
  intro i j next
  by_cases inside : j.val ≤ time
  · have after : i.val ≤ time := by omega
    apply trace.transitions (clip i) (clip j)
    simpa only [clip, Nat.min_eq_left after, Nat.min_eq_left inside] using next
  · change ∃ c, transition program c (states (clip i)) = some (states (clip j))
    rw [last i (by omega), last j (by omega)]
    exact ⟨none, stay⟩

end NPOracle.StackMicrostep
