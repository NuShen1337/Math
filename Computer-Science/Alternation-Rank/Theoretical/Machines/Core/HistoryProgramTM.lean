import Theoretical.Machines.Core.HistoryProgramTMModel

namespace NPOracle.HistoryProgramTM

open Turing StateTransition CircuitEvalTM

private abbrev RunsIn (a b : Cfg) (n : Nat) := Nonempty (EvalsToInTime machine.step a (some b) n)

private theorem step_run {a b : Cfg} (h : machine.step a = some b) : RunsIn a b 1 := ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem then_run {a b c : Cfg} {m n : Nat} (h : RunsIn a b m) (k : RunsIn b c n) : RunsIn a c (m + n) := by
  obtain ⟨h⟩ := h
  obtain ⟨k⟩ := k
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans machine.step m n a b (some c) h k⟩

private theorem widen {a b : Cfg} {m n : Nat} (h : RunsIn a b m) (hle : m ≤ n) : RunsIn a b n := by
  obtain ⟨r⟩ := h
  exact ⟨⟨r.toEvalsTo, r.steps_le_m.trans hle⟩⟩

local macro "history_step" : tactic =>
  `(tactic| simp [machine, TM2.step, TM2.stepAux, instructions, config, jump, literalToken, Function.update] <;> congr <;>
    funext k <;> cases k <;> rfl)

private theorem input_code_length (history : List Bool) : (inputCode history).length = 2 * history.length := by
  induction history <;> simp_all [inputCode, Nat.mul_succ, Nat.add_assoc]

private theorem load_history_run (pattern : List Piece) (history saved : List Bool) (reversed output : List Token) :
    RunsIn (config (some .loadHistory) pattern history saved reversed output)
      (config (some .restoreHistory) pattern [] (history.reverse ++ saved)
        ((inputCode history).reverse ++ reversed) output) (history.length + 1) := by
  induction history generalizing saved reversed with
  | nil =>
    apply step_run
    history_step
  | cons b tail ih =>
    let token := if b then Token.one else Token.zero
    have first : machine.step (config (some .loadHistory) pattern (b :: tail) saved reversed output) =
        some (config (some .loadHistory) pattern tail (b :: saved) (.save :: token :: reversed) output) := by
      cases b <;> history_step
    have run := then_run (step_run first) (ih (b :: saved) (.save :: token :: reversed))
    simpa only [inputCode, token, List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      List.cons_append, List.nil_append, Nat.add_comm 1 (tail.length + 1)] using run

private theorem restore_history_run (pattern : List Piece) (history saved : List Bool) (reversed output : List Token) :
    RunsIn (config (some .restoreHistory) pattern history saved reversed output)
      (config (some .read) pattern (saved.reverse ++ history) [] reversed output) (saved.length + 1) := by
  induction saved generalizing history with
  | nil =>
    apply step_run
    history_step
  | cons b tail ih =>
    have first : machine.step (config (some .restoreHistory) pattern history (b :: tail) reversed output) =
        some (config (some .restoreHistory) pattern (b :: history) tail reversed output) := by history_step
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (tail.length + 1)] using then_run (step_run first) (ih (b :: history))

private theorem expand_run (pattern : List Piece) (history : List Bool) (reversed output : List Token) :
    RunsIn (config (some .read) pattern history [] reversed output)
      (config (some .finish) [] history [] ((expand pattern history).reverse ++ reversed) output)
      (3 * pattern.length + (expand pattern history).length + 1) := by
  induction pattern generalizing reversed with
  | nil =>
    have he : machine.step (config (some .read) [] history [] reversed output) =
      some (config (some .finish) [] history [] reversed output) := by history_step
    simpa [expand] using step_run he
  | cons piece tail ih =>
    cases piece with
    | literal token =>
      have first : machine.step (config (some .read) (.literal token :: tail) history [] reversed output) =
          some (config (some .read) tail history [] (token :: reversed) output) := by history_step
      have run := then_run (step_run first) (ih (token :: reversed))
      have he : expand (.literal token :: tail) history = token :: expand tail history := rfl
      rw [he, List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons, List.length_cons]
      exact widen run (by omega)
    | historyInput =>
      have first : machine.step (config (some .read) (.historyInput :: tail) history [] reversed output) =
          some (config (some .loadHistory) tail history [] reversed output) := by history_step
      have load := load_history_run tail history [] reversed output
      simp only [List.append_nil] at load
      have restore := restore_history_run tail [] history.reverse ((inputCode history).reverse ++ reversed) output
      simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at restore
      have run := then_run (then_run (then_run (step_run first) load) restore) (ih ((inputCode history).reverse ++ reversed))
      simp only [expand, List.flatMap_cons, expandPiece, List.reverse_append, List.append_assoc,
        List.length_append, List.length_cons, input_code_length] at run ⊢
      exact widen run (by omega)

private theorem reverse_run (history : List Bool) (reversed output : List Token) :
    RunsIn (config (some .finish) [] history [] reversed output) (final history (reversed.reverse ++ output))
      (reversed.length + 1) := by
  induction reversed generalizing output with
  | nil =>
    apply step_run
    unfold final
    history_step
  | cons token rest ih =>
    have first : machine.step (config (some .finish) [] history [] (token :: rest) output) =
        some (config (some .finish) [] history [] rest (token :: output)) := by history_step
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (rest.length + 1)] using then_run (step_run first) (ih (token :: output))

/-- One finite TM₂ expands all uses of the history tape, restores that
tape after each use, and writes the entire invocation program. -/
theorem run_history_program (pattern : List Piece) (history : List Bool) :
    RunsIn (start pattern history) (final history (expand pattern history)) (clock pattern history) := by
  have he := expand_run pattern history [] []
  have hr := reverse_run history (expand pattern history).reverse []
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at he hr
  have full := then_run he hr
  exact widen full (by unfold clock; omega)

end NPOracle.HistoryProgramTM

namespace NPOracle.BinaryResidue

open HistoryProgramTM

private theorem expand_literals (bits : List Bool) (tokens : List CircuitEvalTM.Token) :
    (tokens.map Piece.literal).flatMap (expandPiece bits) = tokens := by
  induction tokens with
  | nil => rfl
  | cons token rest ih => simp [expandPiece, ih]

/-- Only one copy of the packed runtime history is supplied. The output
is precisely the prepared program needed by the comparison evaluator. -/
theorem expand_history_program {h : Nat} (history : List (Coefficients h)) (slots : List (QuerySlot h)) :
    expand (historyProgramPattern history.length slots) (List.ofFn (historyBits history)) =
      (historyComparisonJobs history slots).flatMap CircuitEvalTM.Invocation.code := by
  rw [historyComparisonJobs, ← List.filterMap_reverse, historyProgramPattern]
  induction slots.reverse with
  | nil => rfl
  | cons slot tail ih =>
    cases slot with
    | fixed b => simpa [List.filterMap_cons, compareHistoryJob, expand] using ih
    | compare wire expected =>
      simp only [expand, List.flatMap_cons, List.flatMap_append, expandPiece, expand_literals, List.filterMap_cons,
        compareHistoryJob, CircuitEvalTM.Invocation.code, CircuitEvalTM.encodedCircuit, List.append_assoc] at ih ⊢
      rw [ih]

theorem prepare_history_program_tm_clock {h : Nat} (history : List (Coefficients h)) (slots : List (QuerySlot h)) :
    let bits := List.ofFn (historyBits history)
    let pattern := historyProgramPattern history.length slots
    Nonempty (StateTransition.EvalsToInTime HistoryProgramTM.machine.step (start pattern bits)
      (some (final bits ((historyComparisonJobs history slots).flatMap CircuitEvalTM.Invocation.code))) (clock pattern bits)) := by
  dsimp only
  rw [← expand_history_program]
  exact run_history_program _ _

end NPOracle.BinaryResidue
