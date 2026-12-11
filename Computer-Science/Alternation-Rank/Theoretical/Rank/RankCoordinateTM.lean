import Theoretical.Rank.RankCoordinateTMModel
import Theoretical.Rank.RankRowTM
import Theoretical.Rank.RankSign

namespace NPOracle.RankCoordinateTM

open Turing StateTransition

private abbrev step : Cfg → Option Cfg := TM2.step instructions

private abbrev RunsIn (a b : Cfg) (bound : Nat) : Prop :=
  Nonempty (EvalsToInTime step a (some b) bound)

private theorem one {a b : Cfg} (h : step a = some b) : RunsIn a b 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem thenRun {a b c : Cfg} {p q : Nat} (h : RunsIn a b p) (k : RunsIn b c q) :
    RunsIn a c (p + q) := by
  obtain ⟨h⟩ := h
  obtain ⟨k⟩ := k
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans step p q a b (some c) h k⟩

private theorem widen {a b : Cfg} {p q : Nat} (h : RunsIn a b p) (hp : p ≤ q) : RunsIn a b q := by
  obtain ⟨run⟩ := h
  exact ⟨⟨run.toEvalsTo, run.steps_le_m.trans hp⟩⟩

private def rowImage (high : Bool) (v : Verdict) (s : Stacks) (c : RankRowTM.Cfg) : Cfg :=
  config (some (c.l.elim (.afterRow high) (.row high))) { status v with row := c.var } s c.stk

private theorem row_update (s : Stacks) (r : ∀ k, List (RankRowTM.Alphabet k)) (k : RankRowTM.Stack)
    (w : List (RankRowTM.Alphabet k)) :
    Function.update (stores s r) (.row k) w = stores s (Function.update r k w) := by
  funext j
  cases j with
  | row j =>
    by_cases h : j = k
    · subst j; simp [stores]
    · have ne : Stack.row j ≠ .row k := fun h' => h (Stack.row.inj h')
      simp [stores, Function.update_of_ne ne, Function.update_of_ne h]
  | assignment | scratch => simp [stores, Function.update]

private theorem row_aux (high : Bool) (v : Verdict) (s : Stacks) (q : RankRowTM.Code)
    (r : RankRowTM.Register) (e : ∀ k, List (RankRowTM.Alphabet k)) :
    TM2.stepAux (liftRow high q) { status v with row := r } (stores s e) =
      rowImage high v s (TM2.stepAux q r e) := by
  induction q generalizing r e with
  | push k f q ih =>
    simp only [liftRow, TM2.stepAux]
    exact (congrArg (TM2.stepAux (liftRow high q) _) (row_update s e k (f r :: e k))).trans (ih _ _)
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    simp only [liftRow, TM2.stepAux]
    exact (congrArg (TM2.stepAux (liftRow high q) _) (row_update s e k (e k).tail)).trans (ih _ _)
  | load f q ih => exact ih _ _
  | branch f p q hp hq => cases hf : f r <;> simp [liftRow, TM2.stepAux, hf, hp, hq]
  | goto f => rfl
  | halt => rfl

private theorem row_step_lift (high : Bool) (v : Verdict) (s : Stacks) {a b : RankRowTM.Cfg}
    (h : RankRowTM.machine.step a = some b) :
    step (rowImage high v s a) = some (rowImage high v s b) := by
  cases a with
  | mk l r e =>
    cases l with
    | none => cases h
    | some l =>
      change some (TM2.stepAux (RankRowTM.instructions l) r e) = some b at h
      cases h
      exact congrArg some (row_aux high v s (RankRowTM.instructions l) r e)

private def feeding (high : Bool) (v : Verdict) (s : Stacks) (field : List RankInstanceTM.Token)
    (prior : List Bool) : Cfg :=
  config (some (.feed high)) (status v) s (RankRowTM.outputStart field prior).stk

private def afterCarry (finished : Bool) (v : Verdict) (s : Stacks) (field : List RankInstanceTM.Token) : Cfg :=
  config (if finished then none else some (.scan false)) (status v) s (RankRowTM.start field []).stk

local macro "coordinate_step" : tactic =>
  `(tactic| simp [step, config, stores, ready, rowImage, feeding, afterCarry, status, instructions, jump, reject,
    RankRowTM.start, RankRowTM.outputStart, RankRowTM.final, RankRowTM.config, RankRowTM.stores,
    RankRowTM.status, RankRowTM.withEval, CircuitEvalTM.config, Option.elim, TM2.step, TM2.stepAux,
    Function.update] <;> congr <;> funext k <;> cases k with
    | row j => cases j <;> rfl
    | assignment | scratch => rfl)

private theorem scan_cell (s : Stacks) (v : Verdict) (high : Bool) (cell : Cell) (field : List RankInstanceTM.Token) :
    step (ready (.scan high) v { s with counter := cell :: s.counter } field) =
      some (ready (.scan high) v { s with scratch := cell :: s.scratch } field) := by coordinate_step

private theorem scan_end (s : Stacks) (v : Verdict) (high : Bool) (field : List RankInstanceTM.Token) :
    step (ready (.scan high) v { s with counter := [] } field) =
      some (feeding high v { s with counter := [] } field []) := by coordinate_step

private theorem feed_cell (s : Stacks) (v : Verdict) (high : Bool) (cell : Cell) (field : List RankInstanceTM.Token)
    (prior : List Bool) :
    step (feeding high v { s with scratch := cell :: s.scratch } field prior) =
      some (feeding high v { s with counter := cell :: s.counter } field (wordBit high cell :: prior)) := by
  coordinate_step

private theorem feed_end (s : Stacks) (v : Verdict) (high : Bool) (field : List RankInstanceTM.Token)
    (prior : List Bool) :
    step (feeding high v { s with scratch := [] } field prior) =
      some (rowImage high v { s with scratch := [] } (RankRowTM.outputStart field prior)) := by coordinate_step

private theorem row_tapes (field : List RankInstanceTM.Token) (word : List Bool) (out : Bool) :
    (RankRowTM.final field word true out).stk = (RankRowTM.start field word).stk := by
  funext k
  cases k with
  | evaluator k => cases k <;> rfl
  | fields | seen | unread | prior | priorScratch | reverseCode => rfl

private theorem result_step (s : Stacks) (v : Verdict) (high out : Bool) (field : List RankInstanceTM.Token)
    (word : List Bool) :
    step (rowImage high v s (RankRowTM.final field word true out)) =
      some (ready (.clearRow high) (record v high out) s field word) := by
  unfold rowImage
  rw [row_tapes]
  coordinate_step

private theorem clear_bit (s : Stacks) (v : Verdict) (high bit : Bool) (field : List RankInstanceTM.Token)
    (word : List Bool) :
    step (ready (.clearRow high) v s field (bit :: word)) =
      some (ready (.clearRow high) v s field word) := by coordinate_step

private theorem clear_end (s : Stacks) (v : Verdict) (high : Bool) (field : List RankInstanceTM.Token) :
    step (ready (.clearRow high) v s field) =
      some (ready (if high then .increment else .scan true) v s field) := by coordinate_step

private theorem increment_marker (s : Stacks) (v : Verdict) (field : List RankInstanceTM.Token) :
    step (ready .increment v { s with counter := .marker :: s.counter } field) =
      some (ready .increment v { s with scratch := .marker :: s.scratch } field) := by coordinate_step

private theorem increment_one (s : Stacks) (v : Verdict) (field : List RankInstanceTM.Token) :
    step (ready .increment v { s with counter := .bit true :: s.counter } field) =
      some (ready .increment v { s with scratch := .bit false :: s.scratch } field) := by coordinate_step

private theorem increment_zero (s : Stacks) (v : Verdict) (field : List RankInstanceTM.Token) :
    step (ready .increment v { s with counter := .bit false :: s.counter } field) =
      some (ready (.restoreCarry false) v { s with counter := .bit true :: s.counter } field) := by coordinate_step

private theorem increment_end (s : Stacks) (v : Verdict) (field : List RankInstanceTM.Token) :
    step (ready .increment v { s with counter := [] } field) =
      some (ready (.restoreCarry true) v { s with counter := [] } field) := by coordinate_step

private theorem restore_cell (s : Stacks) (v : Verdict) (finished : Bool) (field : List RankInstanceTM.Token)
    (cell : Cell) :
    step (ready (.restoreCarry finished) v { s with scratch := cell :: s.scratch } field) =
      some (ready (.restoreCarry finished) v { s with counter := cell :: s.counter } field) := by coordinate_step

private theorem restore_end (s : Stacks) (v : Verdict) (finished : Bool) (field : List RankInstanceTM.Token) :
    step (ready (.restoreCarry finished) v { s with scratch := [] } field) =
      some (afterCarry finished v { s with scratch := [] } field) := by cases finished <;> coordinate_step

private theorem scan_run (s : Stacks) (v : Verdict) (high : Bool) (field : List RankInstanceTM.Token)
    (cells : List Cell) :
    RunsIn (ready (.scan high) v { s with counter := cells } field)
      (feeding high v { s with counter := [], scratch := cells.reverse ++ s.scratch } field [])
      (cells.length + 1) := by
  induction cells generalizing s with
  | nil => simpa using one (scan_end s v high field)
  | cons c cs ih =>
    have first := one (scan_cell { s with counter := cs } v high c field)
    have rest := ih { s with scratch := c :: s.scratch }
    simpa [List.reverse_cons, List.append_assoc, Nat.add_left_comm] using thenRun first rest

private theorem feed_run (s : Stacks) (v : Verdict) (high : Bool) (field : List RankInstanceTM.Token)
    (cells : List Cell) (prior : List Bool) :
    RunsIn (feeding high v { s with scratch := cells } field prior)
      (rowImage high v { s with scratch := [], counter := cells.reverse ++ s.counter }
        (RankRowTM.outputStart field (cells.reverse.map (wordBit high) ++ prior))) (cells.length + 1) := by
  induction cells generalizing s prior with
  | nil => simpa using one (feed_end s v high field prior)
  | cons c cs ih =>
    have first := one (feed_cell { s with scratch := cs } v high c field prior)
    have rest := ih { s with counter := c :: s.counter } (wordBit high c :: prior)
    simpa [List.reverse_cons, List.append_assoc, Nat.add_left_comm] using thenRun first rest

private theorem clear_run (s : Stacks) (v : Verdict) (high : Bool) (field : List RankInstanceTM.Token)
    (word : List Bool) :
    RunsIn (ready (.clearRow high) v s field word)
      (ready (if high then .increment else .scan true) v s field) (word.length + 1) := by
  induction word with
  | nil => exact one (clear_end s v high field)
  | cons b word ih =>
    simpa [Nat.add_left_comm] using thenRun (one (clear_bit s v high b field word)) ih

private theorem restore_run (s : Stacks) (v : Verdict) (finished : Bool) (field : List RankInstanceTM.Token)
    (cells : List Cell) :
    RunsIn (ready (.restoreCarry finished) v { s with scratch := cells } field)
      (afterCarry finished v { s with scratch := [], counter := cells.reverse ++ s.counter } field)
      (cells.length + 1) := by
  induction cells generalizing s with
  | nil => simpa using one (restore_end s v finished field)
  | cons c cs ih =>
    have first := one (restore_cell { s with scratch := cs } v finished field c)
    have rest := ih { s with counter := c :: s.counter }
    simpa [List.reverse_cons, List.append_assoc, Nat.add_left_comm] using thenRun first rest

private theorem increment_run (v : Verdict) (field : List RankInstanceTM.Token) (cells scratch : List Cell) :
    RunsIn (ready .increment v { counter := cells, scratch := scratch } field)
      (afterCarry (next cells).isNone v
        { counter := scratch.reverse ++ (next cells).getD (reset cells) } field)
      (2 * cells.length + scratch.length + 2) := by
  induction cells generalizing scratch with
  | nil =>
    have first := one (increment_end { scratch := scratch } v field)
    have rest := restore_run {} v true field scratch
    simpa [next, reset, Nat.add_comm, Nat.add_left_comm] using thenRun first rest
  | cons c cells ih =>
    have clock (head : Cell) : 1 + (2 * cells.length + (head :: scratch).length + 2) =
        2 * (cells.length + 1) + scratch.length + 2 := by simp only [List.length_cons]; omega
    cases c with
    | marker =>
      have first := one (increment_marker { counter := cells, scratch := scratch } v field)
      have rest := ih (.marker :: scratch)
      have run := thenRun first rest
      rw [clock] at run
      cases h : next cells <;>
        simpa [next, h, reset, List.reverse_cons, List.append_assoc] using run
    | bit b =>
      cases b with
      | true =>
        have first := one (increment_one { counter := cells, scratch := scratch } v field)
        have rest := ih (.bit false :: scratch)
        have run := thenRun first rest
        rw [clock] at run
        cases h : next cells <;>
          simpa [next, h, reset, List.reverse_cons, List.append_assoc] using run
      | false =>
        have first := one (increment_zero { counter := cells, scratch := scratch } v field)
        have rest := restore_run { counter := .bit true :: cells } v false field scratch
        exact widen (thenRun first rest) (by simp; omega)

private def isMarker : Cell → Bool
  | .marker => true
  | .bit _ => false

private def shape (cells : List Cell) : List Bool := cells.map isMarker

private def digits (cells : List Cell) : Nat := (shape cells).count false

private def value : List Cell → Nat
  | [] => 0
  | .marker :: cells => value cells
  | .bit b :: cells => (if b then 1 else 0) + 2 * value cells

private theorem value_lt (cells : List Cell) : value cells < 2 ^ digits cells := by
  induction cells with
  | nil => decide
  | cons c cells ih =>
    cases c with
    | marker => simpa [value, digits, shape, isMarker] using ih
    | bit b =>
      have e : digits (.bit b :: cells) = digits cells + 1 := by simp [digits, shape, isMarker]
      rw [e, pow_succ]
      cases b <;> simp [value] <;> omega

private theorem next_properties (cells : List Cell) :
    match next cells with
    | none => value cells + 1 = 2 ^ digits cells
    | some out => shape out = shape cells ∧ value out = value cells + 1 := by
  induction cells with
  | nil => rfl
  | cons c cells ih =>
    cases c with
    | marker =>
      cases h : next cells with
      | none => simpa [next, h, value, digits, shape, isMarker] using ih
      | some out =>
        rw [h] at ih
        obtain ⟨hs, hv⟩ := ih
        simp only [next, h, Option.map_some]
        exact ⟨congrArg (true :: ·) hs, hv⟩
    | bit b =>
      cases b with
      | false => simp [next, shape, isMarker, value, Nat.add_comm]
      | true =>
        have e : digits (.bit true :: cells) = digits cells + 1 := by simp [digits, shape, isMarker]
        cases h : next cells with
        | none =>
          rw [h] at ih
          have hi : value cells + 1 = 2 ^ digits cells := ih
          simp only [next, h, Option.map_none, value, ite_true, e, pow_succ]
          omega
        | some out =>
          rw [h] at ih
          obtain ⟨hs, hv⟩ := ih
          simp only [next, h, Option.map_some]
          refine ⟨congrArg (false :: ·) hs, ?_⟩
          simp [value, hv]
          omega

private theorem shape_length {cells other : List Cell} (h : shape cells = shape other) :
    cells.length = other.length := by
  simpa [shape] using congrArg List.length h

private theorem shape_value_injective {cells other : List Cell} (h : shape cells = shape other)
    (hv : value cells = value other) : cells = other := by
  induction cells generalizing other with
  | nil =>
    have hl := shape_length h
    exact (List.length_eq_zero_iff.mp hl.symm).symm
  | cons a cells ih =>
    cases other with
    | nil =>
      have hl := shape_length h
      simp at hl
    | cons b other =>
      have ⟨hh, ht⟩ := List.cons.inj h
      cases a <;> cases b
      · exact congrArg (Cell.marker :: ·) (ih ht hv)
      · contradiction
      · contradiction
      · rename_i a b
        cases a <;> cases b <;>
          simp only [value, ite_true, Bool.false_eq_true, ite_false, Nat.zero_add] at hv
        all_goals first
          | omega
          | have htval : value cells = value other := by omega
            rw [ih ht htval]

private theorem reset_shape {cells other : List Cell} (h : shape cells = shape other) :
    reset cells = reset other := by
  induction cells generalizing other with
  | nil =>
    have hl := shape_length h
    rw [List.length_eq_zero_iff.mp hl.symm]
  | cons a cells ih =>
    cases other with
    | nil =>
      have hl := shape_length h
      simp at hl
    | cons b other =>
      have ⟨hh, ht⟩ := List.cons.inj h
      cases a <;> cases b <;> try contradiction
      · exact congrArg (Cell.marker :: ·) (ih ht)
      · exact congrArg (Cell.bit false :: ·) (ih ht)

private def decodeList (cells : List Cell) (high : Bool) : List Bool := cells.reverse.map (wordBit high)

private def word {n : Nat} (cells : List Cell) (h : cells.length = n) (high : Bool) : Transcript n :=
  fun i => (decodeList cells high).get (i.cast (by simp [decodeList, h]))

private theorem word_ofFn {n : Nat} (cells : List Cell) (h : cells.length = n) (high : Bool) :
    List.ofFn (word cells h high) = decodeList cells high := by
  apply List.ext_getElem (by simp [decodeList, h])
  intro i hi hj
  rw [List.getElem_ofFn]
  rfl

private theorem wireStore_word {n : Nat} (cells : List Cell) (h : cells.length = n) (high : Bool) :
    CircuitEvalTM.wireStore (word cells h high) = cells.map (wordBit high) := by
  rw [CircuitEvalTM.wireStore, word_ofFn, decodeList, ← List.map_reverse, List.reverse_reverse]

private theorem evaluate_setting {n : Nat} (C : BooleanCircuit n) (cells : List Cell) (h : cells.length = n)
    (v : Verdict) (high : Bool) :
    RunsIn (ready (.scan high) v { counter := cells } (RankInstanceTM.fieldCode C))
      (ready (if high then .increment else .scan true)
        (record v high (C.eval (word cells h high))) { counter := cells } (RankInstanceTM.fieldCode C))
      (RankRowTM.outputTime C + 3 * n + 4) := by
  let field := RankInstanceTM.fieldCode C
  let input := word cells h high
  let frame : Stacks := { counter := cells }
  have scan := scan_run {} v high field cells
  have feed := feed_run {} v high field cells.reverse []
  simp only [List.append_nil] at scan
  simp only [List.reverse_reverse, List.append_nil] at feed
  rw [← wireStore_word cells h high] at feed
  have eval := map_timed_run (rowImage high v frame) (fun _ _ => row_step_lift high v frame)
    (RankRowTM.run_one_output C input)
  have result := one (result_step frame v high (C.eval input) field (List.ofFn input))
  have clear := clear_run frame (record v high (C.eval input)) high field (List.ofFn input)
  have run := thenRun (thenRun (thenRun (thenRun scan feed) eval) result) clear
  have clock : cells.length + 1 + (cells.reverse.length + 1) + RankRowTM.outputTime C + 1 + ((List.ofFn input).length + 1) =
      RankRowTM.outputTime C + 3 * n + 4 := by
    simp only [List.length_ofFn, List.length_reverse, h]
    omega
  rw [clock] at run
  exact run

private def test {n : Nat} (C : BooleanCircuit n) (v : Verdict) (cells : List Cell) (h : cells.length = n) : Bool :=
  RankSign.allowed v.positive v.negative (C.eval (word cells h false)) (C.eval (word cells h true))

private theorem run_iteration {n : Nat} (C : BooleanCircuit n) (cells : List Cell) (h : cells.length = n)
    (v : Verdict) :
    RunsIn (ready (.scan false) v { counter := cells } (RankInstanceTM.fieldCode C))
      (afterCarry (next cells).isNone
        { v with low := C.eval (word cells h false), okay := v.okay && test C v cells h }
        { counter := (next cells).getD (reset cells) } (RankInstanceTM.fieldCode C))
      (iterationTime C) := by
  let lo := C.eval (word cells h false)
  let hi := C.eval (word cells h true)
  let middle := record v false lo
  let result := record middle true hi
  have first := evaluate_setting C cells h v false
  have second := evaluate_setting C cells h middle true
  have inc := increment_run result (RankInstanceTM.fieldCode C) cells []
  have run := thenRun (thenRun first second) inc
  have clock : RankRowTM.outputTime C + 3 * n + 4 + (RankRowTM.outputTime C + 3 * n + 4) +
      (2 * cells.length + ([] : List Cell).length + 2) = iterationTime C := by
    simp only [iterationTime, List.length_nil, h]
    omega
  simpa only [clock, result, middle, record, lo, hi, test, List.reverse_nil, List.nil_append,
    Bool.false_eq_true, ite_false, ite_true] using run

private def suffixGood {n : Nat} (C : BooleanCircuit n) (v : Verdict) (cells : List Cell) : Prop :=
  ∀ other (h : other.length = n), shape other = shape cells → value cells ≤ value other → test C v other h = true

private theorem suffix_last {n : Nat} (C : BooleanCircuit n) (v : Verdict) (cells : List Cell)
    (h : cells.length = n) (hv : value cells + 1 = 2 ^ digits cells) :
    test C v cells h = true ↔ suffixGood C v cells := by
  constructor
  · intro ht other hh hs hl
    have hlt := value_lt other
    have he : digits other = digits cells := congrArg (List.count false) hs
    rw [he, ← hv] at hlt
    have eq := shape_value_injective hs (by omega)
    subst other
    exact ht
  · intro hs
    exact hs cells h rfl le_rfl

private theorem suffix_next {n : Nat} (C : BooleanCircuit n) (v : Verdict) (cells later : List Cell)
    (h : cells.length = n) (hs : shape later = shape cells) (hv : value later = value cells + 1) :
    (test C v cells h = true ∧ suffixGood C v later) ↔ suffixGood C v cells := by
  constructor
  · rintro ⟨hc, hnext⟩ other ho hshape hvalue
    by_cases eq : value other = value cells
    · obtain rfl := shape_value_injective hshape eq
      exact hc
    · exact hnext other ho (hshape.trans hs.symm) (by omega)
  · intro h
    exact ⟨h cells _ rfl le_rfl, fun other ho hshape hvalue =>
      h other ho (hshape.trans hs) (by omega)⟩

private theorem run_suffix {n : Nat} (C : BooleanCircuit n) (initialCells : List Cell)
    (h : initialCells.length = n) (v : Verdict) (fuel : Nat)
    (hf : 2 ^ digits initialCells - value initialCells ≤ fuel) :
    ∃ result,
      RunsIn (ready (.scan false) v { counter := initialCells } (RankInstanceTM.fieldCode C))
        (afterCarry true result { counter := reset initialCells } (RankInstanceTM.fieldCode C))
        (fuel * iterationTime C) ∧
      (result.okay = true ↔ v.okay = true ∧ suffixGood C v initialCells) := by
  induction fuel generalizing initialCells v with
  | zero => have hlt := value_lt initialCells; omega
  | succ fuel ih =>
    let updated : Verdict := { v with low := C.eval (word initialCells h false), okay := v.okay && test C v initialCells h }
    have run := run_iteration C initialCells h v
    have hnext := next_properties initialCells
    have budget : iterationTime C + fuel * iterationTime C = fuel.succ * iterationTime C := by
      rw [Nat.succ_mul, Nat.add_comm]
    cases hn : next initialCells with
    | none =>
      rw [hn] at hnext
      simp only [hn, Option.isNone_none, Option.getD_none] at run
      refine ⟨updated, widen run (by rw [← budget]; omega), ?_⟩
      change ((v.okay && test C v initialCells h) = true) ↔ _
      rw [Bool.and_eq_true, suffix_last C v initialCells h hnext]
    | some later =>
      rw [hn] at hnext
      obtain ⟨hs, hv⟩ := hnext
      have hl := (shape_length hs).trans h
      have hd : digits later = digits initialCells := congrArg (List.count false) hs
      have hremain : 2 ^ digits later - value later ≤ fuel := by rw [hd, hv]; omega
      obtain ⟨result, rest, spec⟩ := ih later hl updated hremain
      simp only [hn, Option.isNone_some, Option.getD_some, afterCarry, Bool.false_eq_true, ite_false] at run
      have full := thenRun run rest
      rw [reset_shape hs, budget] at full
      refine ⟨result, full, ?_⟩
      rw [spec]
      have suffix : suffixGood C updated later = suffixGood C v later := rfl
      rw [suffix]
      change ((v.okay && test C v initialCells h) = true ∧ suffixGood C v later) ↔ _
      rw [Bool.and_eq_true, and_assoc, suffix_next C v initialCells later h hs hv]

private theorem assignment_length {n : Nat} (x : Transcript n) (j : Fin n) :
    (assignment x j).length = n := by simp [assignment]

private theorem assignment_shape {n : Nat} (x : Transcript n) (j : Fin n) :
    shape (assignment x j) = (List.ofFn fun i : Fin n => decide (i = j)).reverse := by
  simp only [shape, assignment, List.map_reverse, List.map_ofFn, Function.comp_def]
  congr 1
  apply congrArg List.ofFn
  funext i
  by_cases h : i = j <;> simp [isMarker, h]

private theorem assignment_digits {n : Nat} (x : Transcript n) (j : Fin n) :
    digits (assignment x j) = n - 1 := by
  have trueCount : (shape (assignment x j)).count true = (List.finRange n).count j := by
    rw [assignment_shape, List.count_reverse, List.ofFn_eq_map, List.count_eq_countP,
      List.countP_map, List.count_eq_countP]
    apply congrArg (fun f : Fin n → Bool => (List.finRange n).countP f)
    funext i
    by_cases h : i = j <;> simp [h]
  have one : (shape (assignment x j)).count true = 1 :=
    trueCount.trans (List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange j))
  have counts (bits : List Bool) : bits.count false + bits.count true = bits.length := by
    induction bits with
    | nil => rfl
    | cons b bs ih => cases b <;> simp <;> omega
  have total := counts (shape (assignment x j))
  simp only [shape, List.length_map, assignment_length] at total
  change (List.map isMarker (assignment x j)).count true = 1 at one
  unfold digits shape
  omega

private theorem reset_assignment {n : Nat} (x : Transcript n) (j : Fin n) :
    reset (assignment x j) = assignment (zeroTranscript n) j := by
  simp only [reset, assignment, List.map_reverse, List.map_ofFn, Function.comp_def, zeroTranscript]
  congr 1
  apply congrArg List.ofFn
  funext i
  by_cases h : i = j <;> simp [h]

private theorem reset_value (cells : List Cell) : value (reset cells) = 0 := by
  induction cells with
  | nil => rfl
  | cons c cells ih =>
    cases c <;> simp only [reset, List.map_cons, value, Bool.false_eq_true, ite_false, Nat.zero_add] at ih ⊢ <;>
      simp only [ih, Nat.mul_zero]

private theorem decode_assignment {n : Nat} (x : Transcript n) (j : Fin n) (high : Bool) :
    word (assignment x j) (assignment_length x j) high = RankSign.replace x j high := by
  apply List.ofFn_injective
  rw [word_ofFn, decodeList, assignment, List.reverse_reverse, List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  by_cases h : i = j <;> simp [wordBit, RankSign.replace, h, Function.update_of_ne]

private theorem assignment_of_word {n : Nat} (cells : List Cell) (hlen : cells.length = n) (j : Fin n)
    (hs : shape cells = shape (assignment (zeroTranscript n) j)) :
    assignment (word cells hlen false) j = cells := by
  have hmask : cells.reverse.map isMarker = List.ofFn (fun i : Fin n => decide (i = j)) := by
    rw [assignment_shape (zeroTranscript n) j] at hs
    have hrev := congrArg List.reverse hs
    simpa only [shape, List.map_reverse, List.reverse_reverse] using hrev
  apply List.reverse_injective
  unfold assignment
  rw [List.reverse_reverse]
  apply List.ext_getElem (by simp [hlen])
  intro i hl hr
  have hi : i < n := by simpa only [List.length_ofFn] using hl
  let p : Fin n := ⟨i, hi⟩
  have hm : isMarker cells.reverse[i] = decide (p = j) := by
    have hm := congrArg (fun xs : List Bool => xs[i]?) hmask
    simp only [List.getElem?_map, List.getElem?_eq_getElem hr, List.getElem?_ofFn, dite_eq_left hi,
      Option.map_some, Option.some.injEq] at hm
    exact hm
  have hword : word cells hlen false p = wordBit false cells.reverse[i] := by
    simp only [word, decodeList, List.get_eq_getElem, List.getElem_map]
    rfl
  rw [List.getElem_ofFn]
  change (if p = j then Cell.marker else Cell.bit (word cells hlen false p)) = _
  rw [hword]
  cases he : cells.reverse[i] with
  | marker =>
    have eq : p = j := by simpa [he, isMarker] using hm.symm
    simp [eq]
  | bit b =>
    have ne : p ≠ j := by simpa [he, isMarker] using hm.symm
    simp [ne, wordBit]

private theorem suffix_zero_iff {n : Nat} (C : BooleanCircuit n) (j : Fin n) (v : Verdict) :
    suffixGood C v (assignment (zeroTranscript n) j) ↔ RankSign.scanCoordinate C j v.positive v.negative = true := by
  rw [RankSign.scanCoordinate_true]
  have zero : value (assignment (zeroTranscript n) j) = 0 := by
    have h := reset_value (assignment (zeroTranscript n) j)
    rwa [reset_assignment] at h
  constructor
  · intro h x
    have testWord := h (assignment x j) (assignment_length x j)
      ((assignment_shape x j).trans (assignment_shape (zeroTranscript n) j).symm) (by rw [zero]; exact Nat.zero_le _)
    simpa only [test, decode_assignment, RankSign.coordinateTest] using testWord
  · intro h cells hlen hs _
    let x := word cells hlen false
    have he := assignment_of_word cells hlen j hs
    have eq (high : Bool) : word cells hlen high = RankSign.replace x j high := by
      rw [← decode_assignment x j high]
      apply List.ofFn_injective
      rw [word_ofFn, word_ofFn, show assignment x j = cells from he]
    simpa only [test, eq, RankSign.coordinateTest] using h x

/-- The halted run restores the field and initial assignment, with all
intermediate tapes empty. The returned verdict also records the last low evaluation. -/
theorem run_coordinate_resettable {n : Nat} (C : BooleanCircuit n) (j : Fin n)
    (positive negative : Bool) :
    ∃ v, Nonempty (EvalsToInTime (machine positive negative).step
      (start (RankInstanceTM.fieldCode C) positive negative (assignment (zeroTranscript n) j))
      (some (config none (status v) { counter := assignment (zeroTranscript n) j }
        (RankRowTM.start (RankInstanceTM.fieldCode C) []).stk)) (2 ^ (n - 1) * iterationTime C)) ∧
      v.okay = RankSign.scanCoordinate C j positive negative := by
  let layout := assignment (zeroTranscript n) j
  let v : Verdict := ⟨positive, negative, false, true⟩
  have hlen : layout.length = n := assignment_length _ _
  have number : 2 ^ digits layout - value layout ≤ 2 ^ (n - 1) := by
    change 2 ^ digits (assignment (zeroTranscript n) j) - value layout ≤ _
    rw [assignment_digits]
    exact Nat.sub_le _ _
  obtain ⟨result, run, spec⟩ := run_suffix C layout hlen v (2 ^ (n - 1)) number
  rw [reset_assignment] at run
  refine ⟨result, run, ?_⟩
  apply Bool.eq_iff_iff.mpr
  exact (spec.trans (and_iff_right rfl)).trans (suffix_zero_iff C j v)

/-- Check the changes at one coordinate on every setting of the other
bits. The binary carry skips the marker, and both tapes are restored. -/
theorem run_coordinate {n : Nat} (C : BooleanCircuit n) (j : Fin n) (positive negative : Bool) :
    ∃ c, Nonempty (EvalsToInTime (machine positive negative).step
      (start (RankInstanceTM.fieldCode C) positive negative (assignment (zeroTranscript n) j)) (some c)
        (2 ^ (n - 1) * iterationTime C)) ∧
      (machine positive negative).step c = none ∧
      accepted c = RankSign.scanCoordinate C j positive negative ∧
      assignmentTape c = assignment (zeroTranscript n) j ∧ fieldTape c = RankInstanceTM.fieldCode C := by
  obtain ⟨_, run, verdict⟩ := run_coordinate_resettable C j positive negative
  exact ⟨_, run, rfl, verdict, rfl, rfl⟩

end NPOracle.RankCoordinateTM
