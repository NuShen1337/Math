import Theoretical.Tiling.TilingRoleCountTMModel
import Theoretical.Tiling.TilingSignWord

namespace NPOracle.GridTiling.TilingRoleCountTM

open Turing StateTransition TilingSignWord

private abbrev step : Cfg → Option Cfg := TM2.step instructions
private abbrev RunsIn (a b : Cfg) (n : Nat) : Prop := Nonempty (EvalsToInTime step a (some b) n)

private theorem one {x y : Cfg} (h : step x = some y) : RunsIn x y 1 := ⟨⟨⟨1,h⟩,le_rfl⟩⟩
private theorem thenRun {x y z : Cfg} {p q : Nat} (a : RunsIn x y p) (b : RunsIn y z q) : RunsIn x z (p+q) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans step p q x y (some z) a b⟩

private def tally (s : Frame) (r : Role) : Count → List Unit := fun k =>
  if field r = some k then ()::s.count k else s.count k

private theorem scan_cell (s : Frame) (r : Role) (rs : List Role) :
    step (ready .scan { s with source := r::rs }) =
      some (ready .scan { s with source := rs, saved := r::s.saved, count := tally s r }) := by
  cases r <;> simp [step, ready, config, instructions, tapes, increment, jump, field, TM2.step, TM2.stepAux] <;>
    funext k <;> cases k with
    | count k => cases k <;> rfl
    | _ => rfl

private theorem scan_end (s : Frame) : step (ready .scan { s with source := [] }) =
    some (ready .restore { s with source := [] }) := by
  simp [step, ready, config, instructions, tapes, increment, jump, TM2.step, TM2.stepAux]

private theorem arity_cons (x : Role) (xs : List Role) (k : Count) :
    arity (x::xs) k = (if field x = some k then 1 else 0) + arity xs k := by
  by_cases h : field x = some k <;> simp [arity,h,Nat.add_comm]

private theorem scan_run (s : Frame) (xs : List Role) :
    RunsIn (ready .scan { s with source := xs })
      (ready .restore { s with
        source := []
        saved := xs.reverse ++ s.saved
        count := fun k => List.replicate (arity xs k) () ++ s.count k }) (xs.length+1) := by
  induction xs generalizing s with
  | nil => simpa [arity] using one (scan_end s)
  | cons x xs ih =>
    have r := thenRun (one (scan_cell s x xs)) (ih { s with saved := x::s.saved, count := tally s x })
    have countShape (k : Count) : List.replicate (arity xs k) () ++ tally s x k =
        List.replicate (arity (x::xs) k) () ++ s.count k := by
      by_cases h : field x = some k
      · rw [arity_cons, ite_eq_left h, Nat.add_comm 1, List.replicate_succ', List.append_assoc, List.singleton_append]
        simp [tally,h]
      · simp [arity_cons,tally,h]
    simpa only [List.reverse_cons, List.singleton_append, List.append_assoc, List.length_cons,
      Nat.add_comm 1 (xs.length+1), countShape] using r

private theorem restore_cell (s : Frame) (r : Role) (rs : List Role) :
    step (ready .restore { s with saved := r::rs }) = some (ready .restore { s with saved := rs, source := r::s.source }) := by
  simp [step, ready, config, instructions, tapes, jump, TM2.step, TM2.stepAux]
  funext k
  cases k <;> rfl

private theorem restore_end (s : Frame) : step (ready .restore { s with saved := [] }) =
    some (config none { s with saved := [] }) := by
  simp [step, ready, config, instructions, tapes, jump, TM2.step, TM2.stepAux]

private theorem restore_run (s : Frame) (xs : List Role) :
    RunsIn (ready .restore { s with saved := xs }) (config none { s with saved := [], source := xs.reverse ++ s.source })
      (xs.length+1) := by
  induction xs generalizing s with
  | nil => exact one (restore_end s)
  | cons x xs ih =>
    have r := thenRun (one (restore_cell s x xs)) (ih { s with source := x::s.source })
    simpa only [List.reverse_cons, List.singleton_append, List.append_assoc, List.length_cons,
      Nat.add_comm 1 (xs.length+1)] using r

theorem role_arities (w d : Nat) :
    arity (roles w d) .separator = w+w ∧
    arity (roles w d) .features = Fintype.card (Feature w) ∧ arity (roles w d) .checks = Fintype.card (Check d) := by
  rw [roles_eq_blocks]
  simp [roleBlocks, repeatedMatches, matchingOrder, field, arity, Feature, Check, Matching]
  omega

/-- Count the formula separator, feature, and check fields while restoring
the original role tape for the signs writer. -/
theorem run_role_arities (w d : Nat) :
    Nonempty (EvalsToInTime machine.step (start (roles w d)) (some (final (roles w d))) (timeBound (queryCount w d))) ∧
      (final (roles w d)).stk .source = roles w d ∧
      (final (roles w d)).stk (.count .separator) = List.replicate (w+w) () ∧
      (final (roles w d)).stk (.count .features) = List.replicate (Fintype.card (Feature w)) () ∧
      (final (roles w d)).stk (.count .checks) = List.replicate (Fintype.card (Check d)) () := by
  let rs := roles w d
  have hlen : rs.length = queryCount w d := by simp [rs,roles]
  have a := scan_run {} rs
  have b := restore_run { count := fun k => List.replicate (arity rs k) () } rs.reverse
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse, hlen] at a b
  obtain ⟨x,y,z⟩ := role_arities w d
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · change RunsIn (start rs) (final rs) (timeBound (queryCount w d))
    rw [timeBound, two_mul]
    exact thenRun a b
  · change List.replicate (arity rs .separator) () = _
    rw [x]
  · change List.replicate (arity rs .features) () = _
    rw [y]
  · change List.replicate (arity rs .checks) () = _
    rw [z]

end NPOracle.GridTiling.TilingRoleCountTM
