import Theoretical.Rank.GlobalRankExpandTMModel
import Theoretical.Rank.GlobalRankEncoding
import Theoretical.Machines.Core.TimedMachine
import Mathlib.Tactic.Linarith

namespace NPOracle.GlobalRankExpandTM

open Turing StateTransition
open GlobalRankEncoding (trueField trueFields trueFields_succ expandedHeader)
open ThresholdEncoding (unary)

private abbrev step : Cfg → Option Cfg := TM2.step instructions
private abbrev RunsIn (a b : Cfg) (time : Nat) : Prop := Nonempty (EvalsToInTime step a (some b) time)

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

private abbrev HeaderCfg := TM2.Cfg RankHeaderTM.Alphabet RankHeaderTM.Label RankHeaderTM.Register

private def headerImage (c : HeaderCfg) : Cfg :=
  config (some (c.l.elim .afterHeader Label.header)) { clear with header := c.var } {} c.stk

private theorem header_update (h : ∀ k, List (RankHeaderTM.Alphabet k)) (k : RankHeaderTM.Stack)
    (w : List (RankHeaderTM.Alphabet k)) :
    Function.update (stores {} h) (.header k) w = stores {} (Function.update h k w) := by
  funext j
  cases j with
  | header j =>
    by_cases e : j = k
    · subst j; simp [stores]
    · have ne : Stack.header j ≠ .header k := fun h => e (Stack.header.inj h)
      simp [stores, Function.update_of_ne ne, Function.update_of_ne e]
  | _ => simp [stores, Function.update]

private theorem header_aux (q : RankHeaderTM.Code) (r : RankHeaderTM.Register)
    (h : ∀ k, List (RankHeaderTM.Alphabet k)) :
    TM2.stepAux (liftHeader q) { clear with header := r } (stores {} h) = headerImage (TM2.stepAux q r h) := by
  induction q generalizing r h with
  | push k f q ih =>
    simp only [liftHeader, TM2.stepAux]
    exact (congrArg (TM2.stepAux (liftHeader q) _) (header_update h k (f r :: h k))).trans (ih _ _)
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    simp only [liftHeader, TM2.stepAux]
    exact (congrArg (TM2.stepAux (liftHeader q) _) (header_update h k (h k).tail)).trans (ih _ _)
  | load f q ih => exact ih _ _
  | branch f p q hp hq => cases hf : f r <;> simp [liftHeader, hf, hp, hq]
  | goto f => rfl
  | halt => rfl

private theorem lift_header_step {a b : HeaderCfg} (h : RankHeaderTM.machine.step a = some b) :
    step (headerImage a) = some (headerImage b) := by
  cases a with
  | mk l r tapes =>
    cases l with
    | none => cases h
    | some l =>
      change some (TM2.stepAux (RankHeaderTM.instructions l) r tapes) = some b at h
      cases h
      exact congrArg some (header_aux (RankHeaderTM.instructions l) r tapes)

private theorem init_header (bits : List Bool) : headerImage (initList RankHeaderTM.machine bits) = initList machine bits := by
  unfold headerImage initList config
  congr 1
  funext k
  cases k with | header k => cases k <;> rfl | _ => rfl

local macro "expand_step" : tactic =>
  `(tactic| simp [step, ready, config, stores, clear, instructions, jump, popPresent, emit, headerImage,
    RankHeaderTM.headerFinal, RankHeaderTM.ready, RankHeaderTM.config, RankHeaderTM.clear, Option.elim,
    TM2.step, TM2.stepAux, Function.update] <;> congr <;> funext k <;> cases k with
    | header k => cases k <;> rfl
    | _ => rfl)

private theorem header_accept (h : RankHeaderTM.Header) :
    step (headerImage (RankHeaderTM.headerFinal h)) =
      some (ready .copyWidth {} { source := h.circuits, width := List.replicate h.queries (), signs := h.signs }) := by
  expand_step

private theorem width_bit (s : Work) (h : RankHeaderTM.Stacks) :
    step (ready .copyWidth s { h with width := () :: h.width }) =
      some (ready .copyWidth { s with remaining := () :: s.remaining, backward := true :: s.backward } h) := by
  expand_step

private theorem width_end (s : Work) (h : RankHeaderTM.Stacks) :
    step (ready .copyWidth s { h with width := [] }) =
      some (ready .copySigns { s with backward := false :: s.backward } { h with width := [] }) := by expand_step

private theorem signs_bit (s : Work) (h : RankHeaderTM.Stacks) (b : Bool) :
    step (ready .copySigns s { h with signs := b :: h.signs }) =
      some (ready .copySigns { s with backward := b :: s.backward } h) := by expand_step

private theorem signs_end (s : Work) (h : RankHeaderTM.Stacks) :
    step (ready .copySigns s { h with signs := [] }) = some (ready .nextLocal s { h with signs := [] }) := by expand_step

private theorem local_bit (s : Work) (h : RankHeaderTM.Stacks) :
    step (ready .nextLocal { s with remaining := () :: s.remaining } h) =
      some (ready .copyArity { s with backward := false :: true :: s.backward } h) := by expand_step

private theorem local_end (s : Work) (h : RankHeaderTM.Stacks) :
    step (ready .nextLocal { s with remaining := [] } h) = some (ready .writeOut { s with remaining := [] } h) := by
  expand_step

private theorem arity_bit (s : Work) (h : RankHeaderTM.Stacks) :
    step (ready .copyArity { s with arity := () :: s.arity } h) =
      some (ready .copyArity { s with backward := true :: s.backward } { h with scratch := () :: h.scratch }) := by
  expand_step

private theorem arity_end (s : Work) (h : RankHeaderTM.Stacks) :
    step (ready .copyArity { s with arity := [] } h) =
      some (ready .restoreArity { s with arity := [], backward := true :: false :: false :: false :: s.backward } h) := by
  expand_step

private theorem restore_bit (s : Work) (h : RankHeaderTM.Stacks) :
    step (ready .restoreArity s { h with scratch := () :: h.scratch }) =
      some (ready .restoreArity { s with arity := () :: s.arity } h) := by expand_step

private theorem restore_end (s : Work) (h : RankHeaderTM.Stacks) :
    step (ready .restoreArity s { h with scratch := [] }) =
      some (ready .nextLocal { s with arity := () :: s.arity } { h with scratch := [] }) := by expand_step

private theorem write_bit (s : Work) (h : RankHeaderTM.Stacks) (b : Bool) :
    step (ready .writeOut { s with backward := b :: s.backward } h) =
      some (ready .writeOut s { h with source := b :: h.source }) := by expand_step

private theorem write_end (s : Work) (h : RankHeaderTM.Stacks) :
    step (ready .writeOut { s with backward := [] } h) =
      some (config none { clear with accepted := true } { s with backward := [] } (RankHeaderTM.ready .queries h).stk) := by
  expand_step

private theorem replicate_push {α : Type} (n : Nat) (a : α) (xs : List α) :
    List.replicate n a ++ a :: xs = List.replicate (n + 1) a ++ xs := by
  rw [List.replicate_succ', List.append_assoc, List.singleton_append]

private theorem unary_succ_reverse (n : Nat) : (unary (n + 1)).reverse = (unary n).reverse ++ [true] := by
  simp only [unary, List.replicate_succ, List.cons_append, List.reverse_cons]

private theorem width_run (s : Work) (h : RankHeaderTM.Stacks) (n : Nat) :
    RunsIn (ready .copyWidth s { h with width := List.replicate n () })
      (ready .copySigns { s with remaining := List.replicate n () ++ s.remaining, backward := (unary n).reverse ++ s.backward }
        { h with width := [] }) (n + 1) := by
  induction n generalizing s with
  | zero => exact one (width_end s h)
  | succ n ih =>
    have first := one (width_bit s { h with width := List.replicate n () })
    have rest := ih { s with remaining := () :: s.remaining, backward := true :: s.backward }
    simpa only [replicate_push, List.replicate_succ, unary_succ_reverse, List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (n + 1)] using thenRun first rest

private theorem signs_run (s : Work) (h : RankHeaderTM.Stacks) (signs : List Bool) :
    RunsIn (ready .copySigns s { h with signs := signs })
      (ready .nextLocal { s with backward := signs.reverse ++ s.backward } { h with signs := [] }) (signs.length + 1) := by
  induction signs generalizing s with
  | nil => exact one (signs_end s h)
  | cons b signs ih =>
    have first := one (signs_bit s { h with signs := signs } b)
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (signs.length + 1)] using thenRun first (ih { s with backward := b :: s.backward })

private def arityField (n : Nat) : List Bool := unary n ++ [false, false, true]

private theorem arity_run (s : Work) (h : RankHeaderTM.Stacks) (n : Nat) :
    RunsIn (ready .copyArity { s with arity := List.replicate n () } h)
      (ready .restoreArity { s with arity := [], backward := (arityField n).reverse ++ s.backward }
        { h with scratch := List.replicate n () ++ h.scratch }) (n + 1) := by
  induction n generalizing s h with
  | zero => exact one (arity_end s h)
  | succ n ih =>
    have first := one (arity_bit { s with arity := List.replicate n () } h)
    have rest := ih { s with backward := true :: s.backward } { h with scratch := () :: h.scratch }
    have field : (arityField (n + 1)).reverse = (arityField n).reverse ++ [true] := by
      simp [arityField, unary_succ_reverse, List.reverse_append]
    simpa only [replicate_push, List.replicate_succ, field, List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (n + 1)] using thenRun first rest

private theorem restore_run (s : Work) (h : RankHeaderTM.Stacks) (n : Nat) :
    RunsIn (ready .restoreArity s { h with scratch := List.replicate n () })
      (ready .nextLocal { s with arity := List.replicate (n + 1) () ++ s.arity } { h with scratch := [] }) (n + 1) := by
  induction n generalizing s with
  | zero => exact one (restore_end s h)
  | succ n ih =>
    have first := one (restore_bit s { h with scratch := List.replicate n () })
    have all := thenRun first (ih { s with arity := () :: s.arity })
    rw [replicate_push (n + 1)] at all
    simpa only [List.replicate_succ, Nat.add_comm 1 (n + 1)] using all

private theorem one_local_run (s : Work) (h : RankHeaderTM.Stacks) (n : Nat) :
    RunsIn (ready .nextLocal { s with arity := List.replicate n (), remaining := () :: s.remaining } { h with scratch := [] })
      (ready .nextLocal { s with arity := List.replicate (n + 1) (), backward := (trueField n).reverse ++ s.backward }
         { h with scratch := [] }) (2 * n + 3) := by
  have enter := one (local_bit { s with arity := List.replicate n () } { h with scratch := [] })
  have body := arity_run { s with backward := false :: true :: s.backward } { h with scratch := [] } n
  simp only [List.append_nil] at body
  have exit := restore_run { s with arity := [], backward := (arityField n).reverse ++ false :: true :: s.backward } h n
  simp only [List.append_nil] at exit
  have all := thenRun enter (thenRun body exit)
  have clock : 1 + (n + 1 + (n + 1)) = 2 * n + 3 := by omega
  simpa only [trueField, arityField, List.reverse_append, List.append_assoc, clock, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.singleton_append, List.cons_append] using all

theorem locals_run (s : Work) (h : RankHeaderTM.Stacks) (first count limit : Nat) (room : first + count ≤ limit) :
    RunsIn (ready .nextLocal { s with arity := List.replicate first (), remaining := List.replicate count () } { h with scratch := [] })
      (ready .writeOut
        { s with
          arity := List.replicate (first + count) (), remaining := [],
          backward := (trueFields first count).reverse ++ s.backward } { h with scratch := [] })
      (count * (2 * limit + 3) + 1) := by
  induction count generalizing first s with
  | zero =>
    simpa only [trueFields, List.finRange_zero, List.flatMap_nil, List.reverse_nil, List.nil_append, Nat.zero_mul,
      Nat.zero_add, Nat.add_zero, List.replicate_zero] using
      one (local_end { s with arity := List.replicate first () } { h with scratch := [] })
  | succ count ih =>
    have enter := one_local_run { s with remaining := List.replicate count () } h first
    have rest := ih { s with backward := (trueField first).reverse ++ s.backward } (first + 1) (by omega)
    have all := thenRun enter rest
    have endIndex : first + 1 + count = first + (count + 1) := by omega
    rw [endIndex] at all
    simp only [trueFields_succ, List.reverse_append, List.append_assoc, List.replicate_succ]
    exact widen all (by rw [Nat.add_mul, Nat.one_mul]; omega)

private theorem write_run (s : Work) (h : RankHeaderTM.Stacks) (bits : List Bool) :
    RunsIn (ready .writeOut { s with backward := bits } h)
      (config none { clear with accepted := true } { s with backward := [] }
        (RankHeaderTM.ready .queries { h with source := bits.reverse ++ h.source }).stk) (bits.length + 1) := by
  induction bits generalizing h with
  | nil => exact one (write_end s h)
  | cons b bits ih =>
    have first := one (write_bit { s with backward := bits } h b)
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (bits.length + 1)] using thenRun first (ih { h with source := b :: h.source })

private theorem finish_header (h : RankHeaderTM.Header) :
    let n := h.queries
    let prefixBits := unary n ++ h.signs ++ trueFields 0 n
    RunsIn (headerImage (RankHeaderTM.headerFinal h)) (final h)
      (1 + (n + 1) + (h.signs.length + 1) + (n * (2 * n + 3) + 1) + (prefixBits.length + 1)) := by
  let n := h.queries
  let prefixBits := unary n ++ h.signs ++ trueFields 0 n
  let frame : RankHeaderTM.Stacks := { source := h.circuits }
  have enter := one (header_accept h)
  have width := width_run {} { frame with signs := h.signs } n
  have signs := signs_run { remaining := List.replicate n (), backward := (unary n).reverse } frame h.signs
  have locals := locals_run { backward := h.signs.reverse ++ (unary n).reverse } frame 0 n n (Nat.zero_add n).le
  have write := write_run { arity := List.replicate n () } frame prefixBits.reverse
  simp only [List.append_nil] at width
  simp only [List.replicate_zero, Nat.zero_add] at locals
  simp only [List.reverse_reverse, List.length_reverse] at write
  have same : prefixBits.reverse = (trueFields 0 n).reverse ++ (h.signs.reverse ++ (unary n).reverse) := by
    simp only [prefixBits, List.reverse_append]
  rw [same] at write
  have all := thenRun enter (thenRun width (thenRun signs (thenRun locals write)))
  simpa only [final, expandedHeader, prefixBits, frame, n, Nat.add_assoc] using all

private theorem success_clock {bits : List Bool} {h : RankHeaderTM.Header} (hr : RankHeaderTM.readHeader bits = some h) :
    let n := h.queries
    let L := bits.length
    RankHeaderTM.headerTime n +
      (1 + (n + 1) + (h.signs.length + 1) + (n * (2 * n + 3) + 1) + ((unary n ++ h.signs ++ trueFields 0 n).length + 1)) ≤
      timeBound L := by
  let n := h.queries
  let L := bits.length
  have length := (RankHeaderTM.read_header_success hr).2
  have signs := RankHeaderTM.read_header_sign_length hr
  have nSmall : n ≤ L := by omega
  have sSmall : h.signs.length ≤ L := by omega
  have headTime : RankHeaderTM.headerTime n ≤ 7 * (L + 1) := by
    have same : n * (2 * n + 3) = 2 * (n * n) + 3 * n := by ring
    unfold RankHeaderTM.headerTime
    rw [same]
    dsimp only [n, L]
    omega
  have lTime := Nat.mul_le_mul nSmall (show 2 * n + 3 ≤ 2 * L + 3 by omega)
  have hprefix : (unary n ++ h.signs ++ trueFields 0 n).length ≤ GlobalRankEncoding.lengthBound L := by
    have bound := GlobalRankEncoding.expandedHeader_length hr
    unfold expandedHeader at bound
    simp only [List.length_append] at bound ⊢
    exact (Nat.le_add_right _ h.circuits.length).trans bound
  unfold timeBound GlobalRankEncoding.lengthBound at *
  change RankHeaderTM.headerTime n + (1 + (n + 1) + (h.signs.length + 1) + (n * (2 * n + 3) + 1) +
      ((unary n ++ h.signs ++ trueFields 0 n).length + 1)) ≤ 32 * (L + 1) ^ 2
  nlinarith only [headTime, nSmall, sSmall, lTime, hprefix, Nat.zero_le L, Nat.zero_le (L ^ 2)]

/-- On a well-formed header, expand the global instance in polynomial
time, keeping its exact raw circuit and threshold suffix. -/
theorem run_expand_success {bits : List Bool} {h : RankHeaderTM.Header} (hr : RankHeaderTM.readHeader bits = some h) :
    Nonempty (EvalsToInTime machine.step (initList machine bits) (some (final h)) (timeBound bits.length)) := by
  have run := map_timed_run headerImage (fun _ _ => lift_header_step) (RankHeaderTM.read_header_success hr).1
  rw [init_header] at run
  exact widen (thenRun run (finish_header h)) (success_clock hr)

private theorem header_reject {c : HeaderCfg} (halt : RankHeaderTM.machine.step c = none)
    (reject : RankHeaderTM.result c = none) :
    step (headerImage c) = some (config none clear {} c.stk) := by
  cases c with
  | mk l r t =>
    cases l with
    | some l => cases halt
    | none =>
      have no : r.accepted = false := by
        cases h : r.accepted
        · rfl
        · simp [RankHeaderTM.result, h] at reject
      change some (TM2.stepAux (instructions .afterHeader) { clear with header := r } (stores {} t)) = _
      simp [instructions, clear, no, config]

/-- The compiler agrees with the raw expansion on every input, including
missing unary delimiters and truncated sign tables. -/
theorem run_expand (bits : List Bool) :
    ∃ c, Nonempty (EvalsToInTime machine.step (initList machine bits) (some c) (timeBound bits.length)) ∧
      machine.step c = none ∧ result c = GlobalRankEncoding.expand bits ∧
      c.var.accepted = (RankHeaderTM.readHeader bits).isSome := by
  cases hr : RankHeaderTM.readHeader bits with
  | some h =>
    have out : result (final h) = expandedHeader h := rfl
    exact ⟨final h, run_expand_success hr, rfl, by simpa [GlobalRankEncoding.expand, hr] using out, rfl⟩
  | none =>
    obtain ⟨c, run, halt, reject⟩ := RankHeaderTM.read_header_reject hr
    have accept := map_timed_run headerImage (fun _ _ => lift_header_step) run
    rw [init_header] at accept
    have all := thenRun accept (one (header_reject halt reject))
    exact ⟨_, widen all (by unfold timeBound; nlinarith only [Nat.zero_le bits.length, Nat.zero_le (bits.length ^ 2)]),
      rfl, by simp [result, config, clear, GlobalRankEncoding.expand, hr], rfl⟩

end NPOracle.GlobalRankExpandTM
