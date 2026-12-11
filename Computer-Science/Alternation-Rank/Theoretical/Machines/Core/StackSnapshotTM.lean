import Theoretical.Machines.Core.StackSnapshotTMModel
import Theoretical.Machines.Core.StackPhaseLink

namespace NPOracle.StackSnapshotTM

open Turing StateTransition

variable {K : Type} {Γ : K → Type} [DecidableEq K]

variable [(k : K) → Inhabited (Γ k)]

omit [DecidableEq K] [(k : K) → Inhabited (Γ k)] in
@[simp] private theorem config_source (slots : List K) (l : Option (Label slots)) (a b c : Bank Γ) (i : K) :
    (config slots l a b c).stk (.source i) = a i := rfl

omit [DecidableEq K] [(k : K) → Inhabited (Γ k)] in
@[simp] private theorem config_scratch (slots : List K) (l : Option (Label slots)) (a b c : Bank Γ) (i : K) :
    (config slots l a b c).stk (.scratch i) = b i := rfl

omit [DecidableEq K] [(k : K) → Inhabited (Γ k)] in
@[simp] private theorem config_target (slots : List K) (l : Option (Label slots)) (a b c : Bank Γ) (i : K) :
    (config slots l a b c).stk (.target i) = c i := rfl

private abbrev step (slots : List K) : Cfg slots Γ → Option (Cfg slots Γ) := TM2.step (instructions slots)
private abbrev RunsIn (slots : List K) (a b : Cfg slots Γ) (n : Nat) : Prop :=
  Nonempty (EvalsToInTime (step slots) a (some b) n)

private theorem one {slots : List K} {a b : Cfg slots Γ} (h : step slots a = some b) : RunsIn slots a b 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem thenRun {slots : List K} {a b c : Cfg slots Γ} {p q : Nat}
    (x : RunsIn slots a b p) (y : RunsIn slots b c q) : RunsIn slots a c (p+q) := by
  obtain ⟨x⟩ := x
  obtain ⟨y⟩ := y
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans (step slots) p q a b (some c) x y⟩

private theorem widen {slots : List K} {a b : Cfg slots Γ} {p q : Nat}
    (x : RunsIn slots a b p) (h : p ≤ q) : RunsIn slots a b q := by
  obtain ⟨x⟩ := x
  exact ⟨⟨x.toEvalsTo, x.steps_le_m.trans h⟩⟩

omit [(k : K) → Inhabited (Γ k)] in
private theorem store_source (slots : List K) (l : Option (Label slots)) (a b c : Bank Γ) (k : K) (xs : List (Γ k)) :
    Function.update (config slots l a b c).stk (.source k) xs = (config slots l (Function.update a k xs) b c).stk := by
  funext j
  cases j with
  | source j =>
    by_cases e : j = k
    · subst j
      simp only [Function.update_self, config_source]
    · simp only [Function.update_of_ne (fun h => e (Stack.source.inj h)), config_source, Function.update_of_ne e]
  | _ => rfl

omit [(k : K) → Inhabited (Γ k)] in
private theorem store_scratch (slots : List K) (l : Option (Label slots)) (a b c : Bank Γ) (k : K) (xs : List (Γ k)) :
    Function.update (config slots l a b c).stk (.scratch k) xs = (config slots l a (Function.update b k xs) c).stk := by
  funext j
  cases j with
  | scratch j =>
    by_cases e : j = k
    · subst j
      simp only [Function.update_self, config_scratch]
    · simp only [Function.update_of_ne (fun h => e (Stack.scratch.inj h)), config_scratch, Function.update_of_ne e]
  | _ => rfl

omit [(k : K) → Inhabited (Γ k)] in
private theorem store_target (slots : List K) (l : Option (Label slots)) (a b c : Bank Γ) (k : K) (xs : List (Γ k)) :
    Function.update (config slots l a b c).stk (.target k) xs = (config slots l a b (Function.update c k xs)).stk := by
  funext j
  cases j with
  | target j =>
    by_cases e : j = k
    · subst j
      simp only [Function.update_self, config_target]
    · simp only [Function.update_of_ne (fun h => e (Stack.target.inj h)), config_target, Function.update_of_ne e]
  | _ => rfl

variable {slots : List K} (j : Fin (slots.length+1)) (h : j.val < slots.length)

local notation "slotHere" => slots[j.val]

private theorem save_cell (a b c : Bank Γ) (x : Γ slotHere) (xs ys : List (Γ slotHere)) :
    step slots (ready slots (j,false) (Function.update a slotHere (x :: xs)) (Function.update b slotHere ys) c) =
      some (ready slots (j,false) (Function.update a slotHere xs) (Function.update b slotHere (x :: ys)) c) := by
  change some (TM2.stepAux (instructions (Γ := Γ) slots (j,false)) none
    (config slots (some (j,false)) (Function.update a slotHere (x :: xs)) (Function.update b slotHere ys) c).stk) = _
  simp only [instructions, dite_eq_left h, Bool.false_eq_true, ite_false, TM2.stepAux,
    config_source, Function.update_self, List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some,
    Bool.cond_true, saved, store_source, Function.update_idem, config_scratch, store_scratch, move]
  rfl

private theorem save_end (a b c : Bank Γ) :
    step slots (ready slots (j,false) (Function.update a slotHere []) b c) =
      some (ready slots (j,true) (Function.update a slotHere []) b c) := by
  change some (TM2.stepAux (instructions (Γ := Γ) slots (j,false)) none
    (config slots (some (j,false)) (Function.update a slotHere []) b c).stk) = _
  simp only [instructions, dite_eq_left h, Bool.false_eq_true, ite_false, TM2.stepAux,
    config_source, Function.update_self, List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none,
    Bool.cond_false, store_source, Function.update_idem, move]
  rfl

private theorem write_cell (a b c : Bank Γ) (x : Γ slotHere) (xs ys zs : List (Γ slotHere)) :
    step slots (ready slots (j,true) (Function.update a slotHere ys) (Function.update b slotHere (x :: xs))
      (Function.update c slotHere zs)) = some (ready slots (j,true) (Function.update a slotHere (x :: ys))
        (Function.update b slotHere xs) (Function.update c slotHere (x :: zs))) := by
  change some (TM2.stepAux (instructions (Γ := Γ) slots (j,true)) none
    (config slots (some (j,true)) (Function.update a slotHere ys) (Function.update b slotHere (x :: xs))
      (Function.update c slotHere zs)).stk) = _
  simp only [instructions, dite_eq_left h, ite_true, TM2.stepAux,
    config_scratch, Function.update_self, List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some,
    Bool.cond_true, saved, store_scratch, Function.update_idem, config_source, store_source,
    config_target, store_target, move]
  rfl

private theorem write_end (a b c : Bank Γ) :
    step slots (ready slots (j,true) a (Function.update b slotHere []) c) =
      some (ready slots (⟨j.val+1, by omega⟩,false) a (Function.update b slotHere []) c) := by
  change some (TM2.stepAux (instructions (Γ := Γ) slots (j,true)) none
    (config slots (some (j,true)) a (Function.update b slotHere []) c).stk) = _
  simp only [instructions, dite_eq_left h, ite_true, TM2.stepAux,
    config_scratch, Function.update_self, List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none,
    Bool.cond_false, store_scratch, Function.update_idem, move]
  rfl

include h in
private theorem save_run (a b c : Bank Γ) (xs ys : List (Γ slotHere)) :
    RunsIn slots (ready slots (j,false) (Function.update a slotHere xs) (Function.update b slotHere ys) c)
      (ready slots (j,true) (Function.update a slotHere []) (Function.update b slotHere (xs.reverse ++ ys)) c) (xs.length+1) := by
  induction xs generalizing ys with
  | nil =>
    simpa only [List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add] using
      (one (save_end j h a (Function.update b slotHere ys) c))
  | cons x xs ih =>
    have run := thenRun (one (save_cell j h a b c x xs ys)) (ih (x :: ys))
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (xs.length+1)] using run

include h in
private theorem write_run (a b c : Bank Γ) (xs ys zs : List (Γ slotHere)) :
    RunsIn slots (ready slots (j,true) (Function.update a slotHere ys) (Function.update b slotHere xs) (Function.update c slotHere zs))
      (ready slots (⟨j.val+1, by omega⟩,false) (Function.update a slotHere (xs.reverse ++ ys))
        (Function.update b slotHere []) (Function.update c slotHere (xs.reverse ++ zs))) (xs.length+1) := by
  induction xs generalizing ys zs with
  | nil =>
    simpa only [List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add] using
      (one (write_end j h (Function.update a slotHere ys) b (Function.update c slotHere zs)))
  | cons x xs ih =>
    have run := thenRun (one (write_cell j h a b c x xs ys zs)) (ih (x :: ys) (x :: zs))
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (xs.length+1)] using run

include h in
private theorem copy_current (a c : Bank Γ) :
    RunsIn slots (ready slots (j,false) a (fun _ => []) c)
      (ready slots (⟨j.val+1, by omega⟩,false) a (fun _ => []) (Function.update c slotHere (a slotHere ++ c slotHere)))
      (2*((a slotHere).length+1)) := by
  let b : Bank Γ := fun _ => []
  have first := save_run j h a b c (a slotHere) []
  have second := write_run j h a b c (a slotHere).reverse [] (c slotHere)
  have hb : Function.update b slotHere [] = b := Function.update_eq_self slotHere b
  simp only [Function.update_eq_self, hb, List.reverse_reverse, List.append_nil, List.length_reverse] at first second
  rw [two_mul]
  exact thenRun first second

omit [(k : K) → Inhabited (Γ k)] in
private theorem targets_cons (x : K) (xs : List K) (a c : Bank Γ) (hx : x ∉ xs) :
    targets xs a (Function.update c x (a x ++ c x)) = targets (x::xs) a c := by
  funext i
  by_cases e : i = x
  · subst i
    simp [targets, hx]
  · simp [targets, e]

private theorem copy_suffix (slots : List K) (unique : slots.Nodup) (j : Fin (slots.length+1)) (a c : Bank Γ)
    (bound : Nat) (hlen : ∀ i, (a i).length ≤ bound) :
    RunsIn slots (ready slots (j,false) a (fun _ => []) c)
      (config slots none a (fun _ => []) (targets (slots.drop j.val) a c))
      ((slots.length-j.val)*(2*(bound+1))+1) := by
  by_cases h : j.val < slots.length
  · let i := slots[j.val]
    let next : Fin (slots.length+1) := ⟨j.val+1, by omega⟩
    have current := copy_current j h a c
    have rest := copy_suffix slots unique next a (Function.update c i (a i ++ c i)) bound hlen
    have run := thenRun current rest
    have fresh : i ∉ slots.drop (j.val+1) := by
      have hu := unique.drop (i := j.val)
      rw [List.drop_eq_getElem_cons h] at hu
      exact List.nodup_cons.mp hu |>.1
    change RunsIn slots _ (config slots none a (fun _ => [])
      (targets (slots.drop (j.val+1)) a (Function.update c i (a i ++ c i)))) _ at run
    rw [targets_cons i (slots.drop (j.val+1)) a c fresh, ← List.drop_eq_getElem_cons h] at run
    refine widen run ?_
    have hs : slots.length-j.val = slots.length-(j.val+1)+1 := by omega
    have ha := hlen i
    change 2*((a i).length+1)+( (slots.length-(j.val+1))*(2*(bound+1))+1) ≤ _
    rw [hs, Nat.add_mul, Nat.one_mul]
    omega
  · have atEnd : j.val = slots.length := by have := j.isLt; omega
    have last : step slots (ready slots (j,false) a (fun _ => []) c) =
        some (config slots none a (fun _ => []) c) := by
      change some (TM2.stepAux (instructions (Γ := Γ) slots (j,false)) none _) = _
      simp [instructions, h, config, TM2.stepAux]
    have untouched : targets ([] : List K) a c = c := by funext i; simp [targets]
    simpa [atEnd, untouched] using one last
termination_by slots.length-j.val

/-- Copy each selected tape into the work bank, restoring the template and
emptying the scratch tapes before halting. The time bound charges two steps
per copied cell and two steps per selected tape, plus the final halt. -/
theorem run_snapshot [Fintype K] [(k : K) → Fintype (Γ k)] (slots : List K) (unique : slots.Nodup)
    (input output : K) (src dst : Bank Γ) (bound : Nat) (hlen : ∀ i, (src i).length ≤ bound) :
    Nonempty (EvalsToInTime (machine slots input output (Γ := Γ)).step
      (ready slots (0,false) src (fun _ => []) dst) (some (config slots none src (fun _ => []) (targets slots src dst)))
      (slots.length*(2*(bound+1))+1)) := by
  have run := copy_suffix slots unique 0 src dst bound hlen
  change RunsIn slots _ _ _
  simpa only [Fin.val_zero, Nat.sub_zero, List.drop_zero] using run

end NPOracle.StackSnapshotTM
