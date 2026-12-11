import Theoretical.Tiling.TilingSignTMModel
import Theoretical.Tiling.TilingSignWord
import Theoretical.Tiling.TilingRoleTM
import Mathlib.Tactic.Linarith

namespace NPOracle.GridTiling.TilingSignTM

open Turing StateTransition TilingSignWord

private abbrev step : Cfg → Option Cfg := TM2.step instructions
private abbrev RunsIn (start finish : Cfg) (time : Nat) : Prop := Nonempty (EvalsToInTime step start (some finish) time)

private theorem one {x y : Cfg} (h : step x = some y) : RunsIn x y 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem thenRun {x y z : Cfg} {p q : Nat} (h : RunsIn x y p) (k : RunsIn y z q) :
    RunsIn x z (p + q) := by
  obtain ⟨h⟩ := h
  obtain ⟨k⟩ := k
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans step p q x y (some z) h k⟩

private theorem widen {x y : Cfg} {p q : Nat} (h : RunsIn x y p) (hp : p ≤ q) : RunsIn x y q := by
  obtain ⟨run⟩ := h
  exact ⟨⟨run.toEvalsTo, run.steps_le_m.trans hp⟩⟩

local macro "sign_step" : tactic =>
  `(tactic| simp [step, ready, config, instructions, clear, jump, moveRole, TM2.step, TM2.stepAux,
    Function.update] <;> congr <;> funext k <;> cases k <;> rfl)

private theorem start_row (n : Bool) (v : Role) (s : Tapes) :
    step (ready (.row n) { s with pending := v :: s.pending }) =
      some (config (some (.field n v .reversePrior)) { clear with role := some v } s) := by sign_step

private theorem stop_plane (n : Bool) (s : Tapes) :
    step (ready (.row n) { s with pending := [] }) =
      some (ready (if n then .reverseOutput else .rewind) { s with pending := [] }) := by sign_step

private theorem prior_bit (n : Bool) (v b : Role) (s : Tapes) (r : Register) :
    step (config (some (.field n v .reversePrior)) r { s with prior := b :: s.prior }) =
      some (ready (.field n v .reversePrior) { s with scratch := b :: s.scratch }) := by sign_step

private theorem prior_end (n : Bool) (v : Role) (s : Tapes) (r : Register) :
    step (config (some (.field n v .reversePrior)) r { s with prior := [] }) =
      some (ready (.field n v .emit) { s with prior := [] }) := by sign_step

private theorem reverse_prior (n : Bool) (v : Role) (word : List Role) (s : Tapes) (r : Register) :
    RunsIn (config (some (.field n v .reversePrior)) r { s with prior := word })
      (ready (.field n v .emit) { s with prior := [], scratch := word.reverse ++ s.scratch }) (word.length + 1) := by
  induction word generalizing s r with
  | nil => exact one (prior_end n v s r)
  | cons b word ih =>
    simpa only [List.reverse_cons, List.length_cons, List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (word.length + 1)] using!
      thenRun (one (prior_bit n v b { s with prior := word } r)) (ih { s with scratch := b :: s.scratch } clear)

private theorem emit_bit (n : Bool) (v b : Role) (s : Tapes) :
    step (ready (.field n v .emit) { s with scratch := b :: s.scratch }) =
      some (ready (.field n v .emit) { s with prior := b :: s.prior, reversed := edge n v b :: s.reversed }) := by
  sign_step

private theorem emit_end (n : Bool) (v : Role) (s : Tapes) :
    step (ready (.field n v .emit) { s with scratch := [] }) =
      some (ready (.field n v .pad) { s with scratch := [], reversed := false :: s.reversed }) := by sign_step

private theorem emit_prior (n : Bool) (v : Role) (word : List Role) (s : Tapes) :
    RunsIn (ready (.field n v .emit) { s with scratch := word })
      (ready (.field n v .pad) { s with
        scratch := [], prior := word.reverse ++ s.prior,
        reversed := false :: ((word.map (edge n v)).reverse ++ s.reversed) }) (word.length + 1) := by
  induction word generalizing s with
  | nil => exact one (emit_end n v s)
  | cons b word ih =>
    simpa only [List.map_cons, List.reverse_cons, List.length_cons, List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (word.length + 1)] using!
      thenRun (one (emit_bit n v b { s with scratch := word }))
        (ih { s with prior := b :: s.prior, reversed := edge n v b :: s.reversed })

private theorem pad_bit (n : Bool) (v b : Role) (s : Tapes) :
    step (ready (.field n v .pad) { s with pending := b :: s.pending }) =
      some (ready (.field n v .pad) { s with scratch := b :: s.scratch, reversed := false :: s.reversed }) := by
  sign_step

private theorem pad_end (n : Bool) (v : Role) (s : Tapes) :
    step (ready (.field n v .pad) { s with pending := [] }) =
      some (ready (.field n v .restore) { s with pending := [] }) := by sign_step

private theorem pad_suffix (n : Bool) (v : Role) (word : List Role) (s : Tapes) :
    RunsIn (ready (.field n v .pad) { s with pending := word })
      (ready (.field n v .restore) { s with
        pending := [], scratch := word.reverse ++ s.scratch, reversed := List.replicate word.length false ++ s.reversed })
      (word.length + 1) := by
  induction word generalizing s with
  | nil => exact one (pad_end n v s)
  | cons b word ih =>
    have count : List.replicate word.length false ++ false :: s.reversed =
        List.replicate (word.length + 1) false ++ s.reversed := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    have run := thenRun (one (pad_bit n v b { s with pending := word }))
      (ih { s with scratch := b :: s.scratch, reversed := false :: s.reversed })
    simpa only [List.reverse_cons, List.length_cons, List.append_assoc, List.singleton_append, count,
      Nat.add_comm 1 (word.length + 1)] using! run

private theorem restore_bit (n : Bool) (v b : Role) (s : Tapes) :
    step (ready (.field n v .restore) { s with scratch := b :: s.scratch }) =
      some (ready (.field n v .restore) { s with pending := b :: s.pending }) := by sign_step

private theorem restore_end (n : Bool) (v : Role) (s : Tapes) :
    step (ready (.field n v .restore) { s with scratch := [] }) =
      some (ready (.row n) { s with scratch := [], prior := v :: s.prior }) := by sign_step

private theorem restore_suffix (n : Bool) (v : Role) (word : List Role) (s : Tapes) :
    RunsIn (ready (.field n v .restore) { s with scratch := word })
      (ready (.row n) { s with scratch := [], pending := word.reverse ++ s.pending, prior := v :: s.prior })
      (word.length + 1) := by
  induction word generalizing s with
  | nil => exact one (restore_end n v s)
  | cons b word ih =>
    simpa only [List.reverse_cons, List.length_cons, List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (word.length + 1)] using!
      thenRun (one (restore_bit n v b { s with scratch := word })) (ih { s with pending := b :: s.pending })

private theorem rewind_bit (b : Role) (s : Tapes) :
    step (ready .rewind { s with prior := b :: s.prior }) =
      some (ready .rewind { s with pending := b :: s.pending }) := by sign_step

private theorem rewind_end (s : Tapes) :
    step (ready .rewind { s with prior := [] }) = some (ready (.row true) { s with prior := [] }) := by sign_step

private theorem rewind_word (word : List Role) (s : Tapes) :
    RunsIn (ready .rewind { s with prior := word })
      (ready (.row true) { s with prior := [], pending := word.reverse ++ s.pending }) (word.length + 1) := by
  induction word generalizing s with
  | nil => exact one (rewind_end s)
  | cons b word ih =>
    simpa only [List.reverse_cons, List.length_cons, List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (word.length + 1)] using!
      thenRun (one (rewind_bit b { s with prior := word })) (ih { s with pending := b :: s.pending })

private theorem output_bit (b : Bool) (s : Tapes) :
    step (ready .reverseOutput { s with reversed := b :: s.reversed }) =
      some (ready .reverseOutput { s with output := b :: s.output }) := by sign_step

private theorem output_end (s : Tapes) :
    step (ready .reverseOutput { s with reversed := [] }) = some (config none clear { s with reversed := [] }) := by
  sign_step

private theorem reverse_bits (word : List Bool) (s : Tapes) :
    RunsIn (ready .reverseOutput { s with reversed := word })
      (config none clear { s with reversed := [], output := word.reverse ++ s.output }) (word.length + 1) := by
  induction word generalizing s with
  | nil => exact one (output_end s)
  | cons b word ih =>
    simpa only [List.reverse_cons, List.length_cons, List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (word.length + 1)] using!
      thenRun (one (output_bit b { s with reversed := word })) (ih { s with output := b :: s.output })

private def atRow (n : Bool) (prior rest : List Role) (s : Tapes) : Cfg :=
  ready (.row n) { s with prior := prior.reverse, pending := rest, scratch := [] }

private theorem run_row (n : Bool) (v : Role) (prior rest : List Role) (s : Tapes) :
    RunsIn (atRow n prior (v :: rest) s)
      (atRow n (prior ++ [v]) rest { s with reversed := (row n v prior rest).reverse ++ s.reversed })
      (2 * (prior.length + (v :: rest).length) + 3) := by
  let frame : Tapes := { s with pending := rest, prior := prior.reverse, scratch := [] }
  have first := one (start_row n v frame)
  have collect := reverse_prior n v prior.reverse { frame with prior := [] } { clear with role := some v }
  have emit := emit_prior n v prior { frame with prior := [], scratch := [] }
  have pad := pad_suffix n v rest { frame with
    pending := [], reversed := false :: ((prior.map (edge n v)).reverse ++ frame.reversed) }
  have finish := restore_suffix n v rest.reverse { frame with
    pending := [], scratch := [],
    reversed := List.replicate rest.length false ++ false :: ((prior.map (edge n v)).reverse ++ frame.reversed) }
  dsimp only [frame] at first collect emit pad finish
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at collect emit pad finish
  have run := thenRun first (thenRun collect (thenRun emit (thenRun pad finish)))
  have output : (row n v prior rest).reverse ++ s.reversed =
       List.replicate rest.length false ++ false :: ((prior.map (edge n v)).reverse ++ s.reversed) := by
    rw [row, List.reverse_append, List.reverse_replicate, List.replicate_succ', List.append_assoc, List.append_assoc,
      List.singleton_append]
  have time : 1 + (prior.length + 1 + (prior.length + 1 + (rest.length + 1 + (rest.length + 1)))) =
      2 * (prior.length + (v :: rest).length) + 3 := by simp only [List.length_cons]; omega
  simpa only [atRow, output, List.reverse_append, List.reverse_singleton, List.singleton_append, time] using! run

private theorem run_plane (n : Bool) (prior rest : List Role) (s : Tapes) :
    RunsIn (atRow n prior rest s)
      (ready (if n then .reverseOutput else .rewind) { s with
        prior := (prior ++ rest).reverse, pending := [], scratch := [],
        reversed := (planeFrom n prior rest).reverse ++ s.reversed })
      (rest.length * (2 * (prior.length + rest.length) + 3) + 1) := by
  induction rest generalizing prior s with
  | nil =>
    simpa only [atRow, List.append_nil, planeFrom, List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_mul,
      Nat.zero_add] using! one (stop_plane n { s with prior := prior.reverse, scratch := [] })
  | cons v rest ih =>
    have first := run_row n v prior rest s
    have tail := ih (prior ++ [v]) { s with reversed := (row n v prior rest).reverse ++ s.reversed }
    have total := thenRun first tail
    have length : (prior ++ [v]).length + rest.length = prior.length + (v :: rest).length := by
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]; omega
    have time : 2 * (prior.length + (v :: rest).length) + 3 +
        (rest.length * (2 * ((prior ++ [v]).length + rest.length) + 3) + 1) =
        (v :: rest).length * (2 * (prior.length + (v :: rest).length) + 3) + 1 := by
      rw [length]
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    simpa only [planeFrom, List.reverse_append, List.append_assoc, List.singleton_append, time] using! total

private theorem initial (word : List Role) : initList machine word = atRow false [] word {} := by
  unfold initList atRow ready config
  congr 1
  funext k
  cases k <;> rfl

/-- The row-major writer takes quadratic time in the vertex count, preserving
the zero padding and the order of the positive and negative planes. -/
theorem run_sign_writer (word : List Role) :
    Nonempty (EvalsToInTime machine.step (initList machine word) (some (final word)) (timeBound word.length)) ∧
      machine.step (final word) = none := by
  let pos := planeFrom false [] word
  let neg := planeFrom true [] word
  have first := run_plane false [] word {}
  have reset := rewind_word word.reverse { reversed := pos.reverse }
  have second := run_plane true [] word { reversed := pos.reverse }
  have last := reverse_bits (neg.reverse ++ pos.reverse) { prior := word.reverse }
  simp only [List.nil_append, List.length_nil, Nat.zero_add, List.append_nil, Bool.false_eq_true, ite_false, ite_true] at first second
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse, List.length_append] at reset last
  have second' : RunsIn (ready (.row true) { pending := word, reversed := pos.reverse })
      (ready .reverseOutput { prior := word.reverse, reversed := neg.reverse ++ pos.reverse })
      (word.length * (2 * word.length + 3) + 1) := by
    simpa only [atRow, List.reverse_nil, neg] using! second
  have middle : RunsIn (atRow false [] word {}) (ready .reverseOutput
      { prior := word.reverse, reversed := neg.reverse ++ pos.reverse })
      (word.length * (2 * word.length + 3) + 1 + (word.length + 1 + (word.length * (2 * word.length + 3) + 1))) :=
    thenRun first (thenRun reset second')
  have total := thenRun middle last
  have timed : RunsIn (atRow false [] word {}) (final word)
      ((word.length * (2 * word.length + 3) + 1 + (word.length + 1 + (word.length * (2 * word.length + 3) + 1))) +
        (neg.length + pos.length + 1)) := by
    simpa only [final, planes, pos, neg, List.reverse_append, List.reverse_reverse] using! total
  have lenPos : pos.length = word.length * word.length := by simp only [pos, plane_length, List.length_nil, Nat.zero_add]
  have lenNeg : neg.length = word.length * word.length := by simp only [neg, plane_length, List.length_nil, Nat.zero_add]
  constructor
  · rw [initial]
    refine widen timed ?_
    rw [lenPos, lenNeg]
    unfold timeBound
    nlinarith only [Nat.zero_le (word.length ^ 2)]
  · rfl

theorem run_tiling_sign_writer (w d : Nat) :
    ∃ cfg, Nonempty (EvalsToInTime machine.step (initList machine (roles w d)) (some cfg) (timeBound (queryCount w d))) ∧
      machine.step cfg = none ∧ cfg.stk .output = ThresholdEncoding.encodeSigns (compileSigns (standardLayout w d)) := by
  obtain ⟨run, halt⟩ := run_sign_writer (roles w d)
  refine ⟨final (roles w d), ?_, halt, ?_⟩
  · simpa only [roles, List.length_ofFn] using run
  · exact planes_encode w d

theorem graph_stage_clock (w d : Nat) :
    TilingRoleTM.timeBound w d + timeBound (queryCount w d) ≤ 1050 * (w + d + 1) ^ 4 := by
  let side := w + d + 1
  have width : queryCount w d + 1 ≤ 10 * side ^ 2 := by
    rw [query_count]
    dsimp only [side]
    nlinarith only [Nat.zero_le (w ^ 2), Nat.zero_le (d ^ 2), Nat.zero_le (w * d)]
  have pow : (queryCount w d + 1) ^ 2 ≤ (10 * side ^ 2) ^ 2 := Nat.pow_le_pow_left width 2
  have sideBound : side ^ 2 ≤ side ^ 4 := by
    rw [show side ^ 4 = side ^ 2 * side ^ 2 by ring]
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by unfold side; omega))
  calc
    TilingRoleTM.timeBound w d + timeBound (queryCount w d) ≤ 48 * side ^ 2 + 10 * (10 * side ^ 2) ^ 2 := by
      unfold TilingRoleTM.timeBound timeBound
      exact Nat.add_le_add_left (Nat.mul_le_mul_left 10 pow) _
    _ = 48 * side ^ 2 + 1000 * side ^ 4 := by ring
    _ ≤ 1050 * side ^ 4 := by omega

/-- The second machine reads the actual role tape emitted by the first.
Both counters used to build the layout are unary. -/
theorem run_from_widths (w d : Nat) :
    let layout := TilingRoleTM.final w d
    Nonempty (EvalsToInTime TilingRoleTM.machine.step (TilingRoleTM.start w d) (some layout)
      (TilingRoleTM.timeBound w d)) ∧ TilingRoleTM.machine.step layout = none ∧
      layout.stk .queries = List.replicate (queryCount w d) () ∧
      ∃ c, Nonempty (EvalsToInTime machine.step (initList machine (layout.stk .output)) (some c)
        (timeBound (queryCount w d))) ∧
        machine.step c = none ∧ c.stk .output = ThresholdEncoding.encodeSigns (compileSigns (standardLayout w d)) := by
  obtain ⟨prepared, stopLayout, word, count⟩ := TilingRoleTM.run_roles w d
  obtain ⟨done, write, stopWriter, bits⟩ := run_tiling_sign_writer w d
  refine ⟨prepared, stopLayout, count, done, ?_, stopWriter, bits⟩
  rw [word]
  exact write

end NPOracle.GridTiling.TilingSignTM
