import Theoretical.Machines.Core.StackClearTMModel

namespace NPOracle.StackClearTM

open Turing StateTransition

variable {K : Type} {Γ : K → Type} [DecidableEq K]


private abbrev step (slots : List K) : Cfg (Γ := Γ) slots → Option (Cfg (Γ := Γ) slots) :=
  TM2.step (instructions slots)

private abbrev RunsIn (slots : List K) (x y : Cfg (Γ := Γ) slots) (n : Nat) : Prop :=
  Nonempty (EvalsToInTime (step slots) x (some y) n)

private theorem one {slots : List K} {x y : Cfg (Γ := Γ) slots} (h : step slots x = some y) :
    RunsIn slots x y 1 := ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem thenRun {slots : List K} {x y z : Cfg (Γ := Γ) slots} {p q : Nat}
    (a : RunsIn slots x y p) (b : RunsIn slots y z q) : RunsIn slots x z (p+q) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans (step slots) p q x y (some z) a b⟩

private theorem widen {slots : List K} {x y : Cfg (Γ := Γ) slots} {p q : Nat}
    (a : RunsIn slots x y p) (b : p ≤ q) : RunsIn slots x y q := by
  obtain ⟨a⟩ := a
  exact ⟨⟨a.toEvalsTo, a.steps_le_m.trans b⟩⟩

private theorem cell_step (slots : List K) (j : Label slots) (h : j.val < slots.length)
    (s : Tapes (Γ := Γ)) (b : Γ slots[j.val]) (bits : List (Γ slots[j.val])) :
    step slots (ready slots j (Function.update s slots[j.val] (b :: bits))) =
      some (ready slots j (Function.update s slots[j.val] bits)) := by
  simp [step, instructions, ready, TM2.step, TM2.stepAux, h]

private theorem cell_end (slots : List K) (j : Label slots) (h : j.val < slots.length)
    (s : Tapes (Γ := Γ)) :
    step slots (ready slots j (Function.update s slots[j.val] [])) =
      some (ready slots ⟨j.val+1, by omega⟩ (Function.update s slots[j.val] [])) := by
  simp [step, instructions, ready, TM2.step, TM2.stepAux, h]

private theorem clear_cells (slots : List K) (j : Label slots) (h : j.val < slots.length)
    (s : Tapes (Γ := Γ)) (xs : List (Γ slots[j.val])) :
    RunsIn slots (ready slots j (Function.update s slots[j.val] xs))
      (ready slots ⟨j.val+1, by omega⟩ (Function.update s slots[j.val] [])) (xs.length+1) := by
  induction xs with
  | nil => exact one (cell_end slots j h s)
  | cons b bits ih =>
    have r := thenRun (one (cell_step slots j h s b bits)) ih
    simpa only [List.length_cons, Nat.add_comm 1 (bits.length+1)] using r

private theorem clear_current (slots : List K) (j : Label slots) (h : j.val < slots.length) (s : Tapes (Γ := Γ)) :
    RunsIn slots (ready slots j s) (ready slots ⟨j.val+1, by omega⟩ (Function.update s slots[j.val] []))
      ((s slots[j.val]).length+1) := by
  simpa only [Function.update_eq_self] using clear_cells slots j h s (s slots[j.val])

private theorem erased_cons (k : K) (slots : List K) (s : Tapes (Γ := Γ)) :
    erased slots (Function.update s k []) = erased (k :: slots) s := by
  funext j
  by_cases e : j = k
  · subst j
    simp [erased]
  · simp [erased, e]

private theorem clear_suffix (slots : List K) (j : Label slots) (s : Tapes (Γ := Γ))
    (bound : Nat) (hlen : ∀ k, (s k).length ≤ bound) :
    RunsIn slots (ready slots j s) ⟨none, false, erased (slots.drop j.val) s⟩
      ((slots.length-j.val)*(bound+1)+1) := by
  by_cases h : j.val < slots.length
  · let k := slots[j.val]
    let t := Function.update s k []
    let next : Label slots := ⟨j.val+1, by omega⟩
    have ht (i : K) : (t i).length ≤ bound := by
      by_cases e : i = k
      · subst i
        simp [t]
      · simpa [t, Function.update_of_ne e] using hlen i
    have a := clear_current slots j h s
    have b := clear_suffix slots next t bound ht
    have r := thenRun a b
    change RunsIn slots _ ⟨none, false, erased (slots.drop (j.val+1)) (Function.update s slots[j.val] [])⟩ _ at r
    rw [erased_cons, ← List.drop_eq_getElem_cons h] at r
    refine widen r ?_
    have n : slots.length-j.val = (slots.length-(j.val+1))+1 := by omega
    have hk := hlen k
    change (s k).length+1+((slots.length-(j.val+1))*(bound+1)+1) ≤ _
    rw [n, Nat.add_mul, Nat.one_mul]
    omega
  · have eq : j.val = slots.length := by have fit := j.isLt; omega
    have stop : step slots (ready slots j s) = some (⟨none, false, s⟩ : Cfg (Γ := Γ) slots) := by
      simp [step, instructions, ready, TM2.step, TM2.stepAux, h]
    have untouched : erased [] s = s := by funext k; simp [erased]
    simpa [eq, untouched] using one stop
termination_by slots.length-j.val

/-- Clear the selected tapes and preserve every other tape. The machine
spends one step per discarded cell and at most one additional step per
selected tape, plus its halt step. -/
theorem run_clear [Fintype K] (slots : List K) (input output : K) [Fintype (Γ input)]
    (s : Tapes (Γ := Γ)) (bound : Nat) (hlen : ∀ k, (s k).length ≤ bound) :
    Nonempty (EvalsToInTime (machine slots input output (Γ := Γ)).step (ready slots 0 s)
      (some (final slots s)) (slots.length*(bound+1)+1)) := by
  have h := clear_suffix slots 0 s bound hlen
  change RunsIn slots (ready slots 0 s) (final slots s) (slots.length*(bound+1)+1)
  simpa [final] using h

end NPOracle.StackClearTM
