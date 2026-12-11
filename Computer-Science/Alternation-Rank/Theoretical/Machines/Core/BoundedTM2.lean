import Theoretical.Machines.Core.BoundedTM2Model
import Mathlib.Tactic

namespace NPOracle.BoundedTM2

open Turing StateTransition

variable {K Λ σ : Type} {Γ : K → Type} [DecidableEq K]

private theorem tail_length_le {A : Type} (tape : List A) : tape.tail.length ≤ tape.length := by
  simp

private theorem push_size {s : ∀ k, List (Γ k)} {limit : Nat} (hs : ∀ k, (s k).length ≤ limit)
    (slot : K) (sym : Γ slot) :
    ∀ k, ((Function.update s slot (sym :: s slot)) k).length ≤ limit + 1 := by
  intro k
  by_cases he : k = slot
  · subst k
    simpa using Nat.add_le_add_right (hs slot) 1
  · exact (by simpa [Function.update_of_ne he] using (hs k).trans (Nat.le_succ limit))

private theorem pop_size {s : ∀ k, List (Γ k)} {limit : Nat} (hs : ∀ k, (s k).length ≤ limit) (slot : K) :
    ∀ k, ((Function.update s slot (s slot).tail) k).length ≤ limit := by
  intro k
  by_cases he : k = slot
  · subst k
    simpa using (tail_length_le (s slot)).trans (hs slot)
  · simpa [Function.update_of_ne he] using hs k

/-- Actual stack use increases by at most the number of pushes on the
longest branch of the executed statement. -/
theorem step_aux_stack_size (code : TM2.Stmt Γ Λ σ) (r : σ) (s : ∀ k, List (Γ k))
    (limit : Nat) (hs : ∀ k, (s k).length ≤ limit) :
    ∀ k, ((TM2.stepAux code r s).stk k).length ≤ limit + pushBound code := by
  induction code generalizing r s limit with
  | push slot f next ih =>
    simp only [TM2.stepAux, pushBound]
    simpa only [Nat.add_assoc, Nat.add_comm 1] using ih r _ (limit + 1) (push_size hs slot (f r))
  | peek slot f next ih => exact ih _ s limit hs
  | pop slot f next ih => exact ih _ _ limit (pop_size hs slot)
  | load f next ih => exact ih _ s limit hs
  | branch f yes no ihYes ihNo =>
    cases h : f r
    · intro k
      simpa [h, pushBound] using (ihNo r s limit hs k).trans (Nat.add_le_add_left (le_max_right _ _) limit)
    · intro k
      simpa [h, pushBound] using (ihYes r s limit hs k).trans (Nat.add_le_add_left (le_max_left _ _) limit)
  | goto _ | halt => exact hs

theorem machine_push_bound (machine : FinTM2) (label : machine.Λ) : pushBound (machine.m label) ≤ machinePushBound machine := by
  let : Fintype machine.Λ := machine.ΛFin
  exact Finset.le_sup (f := fun l : machine.Λ => pushBound (machine.m l)) (Finset.mem_univ label)

theorem step_stutter_stack_size (machine : FinTM2) (state : machine.Cfg) (limit : Nat)
    (hs : ∀ k, (state.stk k).length ≤ limit) :
    ∀ k, ((stepStutter machine.m state).stk k).length ≤ limit + machinePushBound machine := by
  obtain ⟨label, r, s⟩ := state
  cases label with
  | none => exact fun k => (hs k).trans (Nat.le_add_right _ _)
  | some label =>
    intro k
    exact (step_aux_stack_size (machine.m label) r s limit hs k).trans (Nat.add_le_add_left (machine_push_bound _ _) _)

@[simp] theorem head_cell_encode {A : Type} {cap : Nat} (h : 0 < cap) (s : List A) :
    headCell (encodeTape cap s) = s.head? := by
  rw [headCell, dite_eq_left h]
  cases s <;> rfl

theorem push_cell_encode {A : Type} (cap : Nat) (sym : A) (s : List A) :
    pushCell sym (encodeTape cap s) = encodeTape cap (sym :: s) := by
  funext i
  change (if i.val = 0 then some sym else s[i.val - 1]?) = (sym :: s)[i.val]?
  rw [List.getElem?_cons]

theorem pop_cell_encode {A : Type} {cap : Nat} (s : List A) (h : s.length ≤ cap) :
    popCell (encodeTape cap s) = encodeTape cap s.tail := by
  funext i
  rw [popCell, encodeTape, List.getElem?_tail]
  split
  · rfl
  · exact (List.getElem?_eq_none (by omega)).symm

private theorem encode_update (cap : Nat) (s : ∀ k, List (Γ k)) (slot : K) (tape : List (Γ slot)) :
    Function.update (fun k => encodeTape cap (s k)) slot (encodeTape cap tape) =
      (fun k => encodeTape cap ((Function.update s slot tape) k)) := by
  funext k
  by_cases h : k = slot
  · subst k
    simp
  · simp [Function.update_of_ne h]

/-- Throughout a statement, every slot needed by a pop remains available
in the finite cell array. The label, register and every stack cell agree
with the ordinary list-based TM₂ semantics. -/
theorem execute_statement_correct {cap : Nat} (hc : 0 < cap) (code : TM2.Stmt Γ Λ σ) (r : σ) (s : ∀ k, List (Γ k))
    (hs : ∀ k, (s k).length + pushBound code ≤ cap) :
    executeStatement code r (fun k => encodeTape cap (s k)) = encode cap (TM2.stepAux code r s) := by
  induction code generalizing r s with
  | push slot f next ih =>
    simp only [executeStatement, push_cell_encode, encode_update, TM2.stepAux]
    apply ih
    intro k
    by_cases h : k = slot
    · subst k
      simpa [pushBound, Nat.add_assoc, Nat.add_comm 1] using hs slot
    · have hk := hs k
      simp only [pushBound] at hk
      simp only [Function.update_of_ne h]
      omega
  | peek slot f next ih =>
    simpa only [executeStatement, head_cell_encode hc, TM2.stepAux] using ih (f r (s slot).head?) s hs
  | pop slot f next ih =>
    have hslot : (s slot).length ≤ cap := (Nat.le_add_right _ _).trans (hs slot)
    simp only [executeStatement, head_cell_encode hc, pop_cell_encode _ hslot, encode_update, TM2.stepAux]
    apply ih
    intro k
    by_cases h : k = slot
    · subst k
      simp only [Function.update_self]
      exact (Nat.add_le_add_right (tail_length_le (s slot)) _).trans (hs slot)
    · simpa [Function.update_of_ne h, pushBound] using hs k
  | load f next ih => exact ih (f r) s hs
  | branch f yes no ihYes ihNo =>
    cases ht : f r
    · simp only [executeStatement, ht, Bool.false_eq_true, ite_false, TM2.stepAux, Bool.cond_false]
      exact ihNo r s (fun k => (Nat.add_le_add_left (le_max_right _ _) _).trans (hs k))
    · simp only [executeStatement, ht, ite_true, TM2.stepAux, Bool.cond_true]
      exact ihYes r s (fun k => (Nat.add_le_add_left (le_max_left _ _) _).trans (hs k))
  | goto _ | halt => rfl

theorem step_cells_correct (machine : FinTM2) {cap : Nat} (hc : 0 < cap) (state : machine.Cfg)
    (hs : ∀ k, (state.stk k).length + machinePushBound machine ≤ cap) :
    stepCells machine.m (encode cap state) = encode cap (stepStutter machine.m state) := by
  obtain ⟨label, r, s⟩ := state
  cases label with
  | none => rfl
  | some label =>
    exact execute_statement_correct hc (machine.m label) r s
      (fun k => (Nat.add_le_add_left (machine_push_bound machine label) _).trans (hs k))

theorem iterate_stutter_stack_size (machine : FinTM2) (state : machine.Cfg) (limit ticks : Nat)
    (hs : ∀ k, (state.stk k).length ≤ limit) :
    ∀ k, (((advance machine)^[ticks] state).stk k).length ≤ limit + ticks * machinePushBound machine := by
  induction ticks with
  | zero => simpa only [Function.iterate_zero, id_eq, Nat.zero_mul, Nat.add_zero] using hs
  | succ ticks ih =>
    rw [Function.iterate_succ_apply']
    simpa only [advance, Nat.succ_mul, Nat.add_assoc] using step_stutter_stack_size machine _ _ ih

/-- The same capacity suffices for all layers of a computation with a
fixed clock. Each stack obtains one constant reserve per simulated step. -/
theorem simulate_clock (machine : FinTM2) (state : machine.Cfg) (limit ticks cap : Nat)
    (hc : 0 < cap) (hspace : limit + ticks * machinePushBound machine ≤ cap)
    (hs : ∀ k, (state.stk k).length ≤ limit) :
    (stepCells machine.m)^[ticks] (encode cap state) = encode cap ((advance machine)^[ticks] state) := by
  induction ticks with
  | zero => rfl
  | succ ticks ih =>
    have stepBound : limit + ticks * machinePushBound machine + machinePushBound machine ≤ cap := by
      simpa only [Nat.succ_mul, Nat.add_assoc] using hspace
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih ((Nat.le_add_right _ _).trans stepBound)]
    exact step_cells_correct machine hc _ (fun k =>
      (Nat.add_le_add_right (iterate_stutter_stack_size machine state limit ticks hs k) _).trans stepBound)

private theorem iterate_eq_stutter (machine : FinTM2) (ticks : Nat) (a b : machine.Cfg)
    (h : (flip bind machine.step)^[ticks] (some a) = some b) : (advance machine)^[ticks] a = b := by
  induction ticks generalizing a with
  | zero => exact Option.some.inj h
  | succ ticks ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind machine.step)^[ticks] (machine.step a) = some b at h
    cases he : machine.step a with
    | none =>
      have hnone : (flip bind machine.step)^[ticks] (none : Option machine.Cfg) = none :=
        Function.iterate_fixed (f := flip bind machine.step) rfl ticks
      rw [he, hnone] at h
      cases h
    | some after =>
      have ha : advance machine a = after := by
        change (machine.step a).getD a = after
        rw [he]
        rfl
      rw [ha]
      rw [he] at h
      exact ih after h

/-- Continue a verified timed run up to the entire fixed clock by keeping
the halting configuration unchanged. -/
theorem run_at_fixed_clock (machine : FinTM2) {a b : machine.Cfg} {ticks : Nat}
    (run : EvalsToInTime machine.step a (some b) ticks) (halted : b.l = none) :
    (advance machine)^[ticks] a = b := by
  obtain ⟨extra, he⟩ := Nat.exists_eq_add_of_le run.steps_le_m
  have hfixed : advance machine b = b := by
    obtain ⟨label, _, _⟩ := b
    cases halted
    rfl
  rw [he, Nat.add_comm run.steps, Function.iterate_add_apply,
    iterate_eq_stutter machine run.steps a b run.evals_in_steps, Function.iterate_fixed hfixed]

end NPOracle.BoundedTM2
