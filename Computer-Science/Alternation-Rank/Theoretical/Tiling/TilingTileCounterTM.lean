import Theoretical.Tiling.TilingTileCounterTMModel
import Theoretical.Tiling.TilingTileCounterRecipe

namespace NPOracle.GridTiling.TilingTileCounterTM

open Turing StateTransition TilingTileSeedRecipe

noncomputable section

private abbrev step : Cfg → Option Cfg := TM2.step instructions
private abbrev RunsIn (a b : Cfg) (n : Nat) : Prop := Nonempty (EvalsToInTime step a (some b) n)

private theorem one {x y : Cfg} (h : step x = some y) : RunsIn x y 1 := ⟨⟨⟨1,h⟩,le_rfl⟩⟩
private theorem thenRun {x y z : Cfg} {p q : Nat} (a : RunsIn x y p) (b : RunsIn y z q) : RunsIn x z (p+q) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans step p q x y (some z) a b⟩
private theorem widen {x y : Cfg} {p q : Nat} (a : RunsIn x y p) (h : p ≤ q) : RunsIn x y q := by
  obtain ⟨a⟩ := a
  exact ⟨⟨a.toEvalsTo, a.steps_le_m.trans h⟩⟩

private def addResult (t : Task) (s : Tapes) : Tapes := Function.update s (.result t.2) (s (.basis t.1) ++ s (.result t.2))

private theorem copy_task (j : Position) (h : j.val < operations.length) (s : Tapes) (empty : s .scratch = []) :
    RunsIn (ready (j,.save) s) (ready (advance j h) (addResult operations[j.val] s))
      (2*((s (.basis operations[j.val].1)).length+1)) := by
  let p := phase j h
  let t := operations[j.val]
  let xs := s (.basis t.1)
  let ys := s (.result t.2)
  have injective : Function.Injective p.slot := by intro a b eq; cases a <;> cases b <;> cases eq <;> rfl
  have placed : StackPhaseLink.place p s (StackCopyTM.start xs ys).stk = s := by
    apply StackPhaseLink.place_agrees p injective
    · intro k
      cases k with
      | scratch => exact empty
      | _ => rfl
    · intro _ _
      rfl
  have updated : (StackCopyTM.final xs ys).stk = Function.update (StackCopyTM.start xs ys).stk .target (xs++ys) := by
    funext k
    cases k <;> rfl
  have program (l : StackCopyTM.Label) : instructions (p.label l) = StackPhaseLink.code p (StackCopyTM.instructions l) := dite_eq_left h
  have r := StackPhaseLink.embed_run p injective (fun _ => rfl) s StackCopyTM.instructions instructions program (StackCopyTM.run_copy xs ys)
  unfold StackPhaseLink.image at r
  rw [updated, ← StackPhaseLink.place_update p injective, placed] at r
  exact r

private def tally (basis : CounterTerm → List Unit) (s : CountSource) : List Task → Nat
  | [] => 0
  | (term,dst)::rest => (if s = dst then (basis term).length else 0) + tally basis s rest

private theorem tally_append (basis : CounterTerm → List Unit) (s : CountSource) (a b : List Task) :
    tally basis s (a++b) = tally basis s a + tally basis s b := by
  induction a with
  | nil => simp [tally]
  | cons x xs ih =>
    obtain ⟨term,dst⟩ := x
    simp only [List.cons_append, tally, ih, Nat.add_assoc]

private theorem tally_terms (basis : CounterTerm → List Unit) (s dst : CountSource) (ts : List CounterTerm) :
    tally basis s (ts.map (fun term => (term,dst))) = if s=dst then (ts.flatMap basis).length else 0 := by
  induction ts with
  | nil => simp [tally]
  | cons t ts ih =>
    rw [List.map_cons, tally, List.flatMap_cons, List.length_append, ih]
    by_cases he : s=dst <;> simp [he]

private theorem tally_sources (basis : CounterTerm → List Unit) (s : CountSource) (ks : List CountSource) (unique : ks.Nodup) :
    tally basis s (ks.flatMap fun dst => (counterTerms dst).map (fun t => (t,dst))) =
      if s∈ks then ((counterTerms s).flatMap basis).length else 0 := by
  induction ks with
  | nil => simp [tally]
  | cons dst rest ih =>
    obtain ⟨fresh, distinct⟩ := List.nodup_cons.mp unique
    rw [List.flatMap_cons, tally_append, tally_terms, ih distinct]
    by_cases e : s=dst
    · subst s
      simp [fresh]
    · simp [e]

private theorem unit_list (xs : List Unit) : List.replicate xs.length () = xs := by
  induction xs with
  | nil => rfl
  | cons u xs ih => cases u; simp [List.replicate_succ, ih]

private def completed (basis : CounterTerm → List Unit) (ts : List Task) (s : Tapes) : Tapes
  | .result k => List.replicate (tally basis k ts) () ++ s (.result k)
  | k => s k

private theorem completed_cons (basis : CounterTerm → List Unit) (t : Task) (ts : List Task) (s : Tapes)
    (stored : ∀ term, s (.basis term) = basis term) :
    completed basis ts (addResult t s) = completed basis (t::ts) s := by
  funext k
  cases k with
  | result k =>
    obtain ⟨term,dst⟩ := t
    by_cases eq : k = dst
    · subst k
      simp only [completed, addResult, Function.update_self, tally, ite_true, stored]
      nth_rewrite 1 [← unit_list (basis term)]
      rw [← List.append_assoc, List.replicate_append_replicate, Nat.add_comm]
    · simp [completed, addResult, tally, eq]
  | _ => rfl

private theorem run_suffix (basis : CounterTerm → List Unit) (j : Position) (s : Tapes)
    (stored : ∀ term, s (.basis term) = basis term) (empty : s .scratch = []) (bound : Nat)
    (fits : ∀ term, (basis term).length ≤ bound) :
    RunsIn (ready (j,.save) s) ⟨none, none, completed basis (operations.drop j.val) s⟩
      ((operations.length-j.val)*(2*(bound+1))+1) := by
  by_cases h : j.val < operations.length
  · let t := operations[j.val]
    let next := (advance j h).1
    have hCopy := copy_task j h s empty
    have a : RunsIn (ready (j,.save) s) (ready (advance j h) (addResult t s)) (2*(bound+1)) :=
      widen hCopy (Nat.mul_le_mul_left _ (Nat.succ_le_succ (by rw [stored]; exact fits _)))
    have b := run_suffix basis next (addResult t s) stored empty bound fits
    have r := thenRun a b
    change RunsIn _ ⟨none, none, completed basis (operations.drop (j.val+1)) (addResult t s)⟩ _ at r
    rw [completed_cons basis t _ s stored, ← List.drop_eq_getElem_cons h] at r
    rw [show operations.length-j.val = 1+(operations.length-(j.val+1)) by omega, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    exact r
  · have done : j.val = operations.length := by have := j.isLt; omega
    have last : step (ready (j,.save) s) = some ⟨none, none, s⟩ := by
      change some (TM2.stepAux (instructions (j,.save)) none s) = _
      simp [instructions, h, TM2.stepAux]
    have same : completed basis [] s = s := by funext k; cases k <;> simp [completed, tally]
    simpa [done, same] using one last
termination_by operations.length-j.val
decreasing_by simp only [advance]; omega

/-- Execute the fixed table of unary additions and produce every template
counter from its basis tapes. -/
theorem run_counters (basis : CounterTerm → List Unit) (bound : Nat) (fits : ∀ term, (basis term).length ≤ bound) :
    Nonempty (EvalsToInTime machine.step (start basis) (some (final basis)) (timeBound bound)) := by
  have r := run_suffix basis 0 (initialTapes basis) (fun _ => rfl) rfl bound fits
  have eq : completed basis operations (initialTapes basis) = finalTapes basis := by
    funext k
    cases k with
    | result c =>
      have member : c ∈ sources := by simp [sources]
      have tc : tally basis c operations = ((counterTerms c).flatMap basis).length := by
        unfold operations
        rw [tally_sources basis c sources (Finset.nodup_toList _), ite_eq_left member]
      simp only [completed, tc, initialTapes, List.append_nil, finalTapes, unit_list]
    | _ => rfl
  change RunsIn (start basis) (final basis) (timeBound bound)
  simpa only [start, final, timeBound, Fin.val_zero, Nat.sub_zero, List.drop_zero, eq] using r

end

end NPOracle.GridTiling.TilingTileCounterTM
