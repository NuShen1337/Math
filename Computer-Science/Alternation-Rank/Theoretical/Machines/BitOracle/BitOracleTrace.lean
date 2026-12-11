import Theoretical.Machines.BitOracle.BitOracleTraceModel
import Theoretical.Machines.Core.TimedMachine

namespace NPOracle.BitOracleTime

open StateTransition

variable {α β : Type} {step : α → Option α} {ask : α → Option (List Bool)} {a b c : α}
  {p q : Nat} {pLog qLog : List (List Bool)}

theorem Trace.append (first : Trace step ask a b p pLog) (second : Trace step ask b c q qLog) :
    Trace step ask a c (p + q) (pLog ++ qLog) := by
  induction first with
  | refl => simpa only [Nat.zero_add, List.nil_append] using second
  | next h rest ih =>
    simpa only [Nat.add_right_comm, List.append_assoc] using Trace.next h (ih second)

theorem Trace.map {nextStep : β → Option β} {nextAsk : β → Option (List Bool)} (image : α → β)
    (preserve : ∀ x y, step x = some y → nextStep (image x) = some (image y))
    (trace : ∀ x y, step x = some y → nextAsk (image x) = ask x) (run : Trace step ask a b p pLog) :
    Trace nextStep nextAsk (image a) (image b) p pLog := by
  induction run with
  | refl => exact .refl _
  | next h rest ih =>
    simpa only [trace _ _ h] using Trace.next (preserve _ _ h) ih

theorem TraceWithin.follow (first : TraceWithin step ask a b p pLog)
    (second : TraceWithin step ask b c q qLog) : TraceWithin step ask a c (p + q) (pLog ++ qLog) := by
  obtain ⟨n, hn, ran⟩ := first
  obtain ⟨m, hm, done⟩ := second
  exact ⟨n + m, Nat.add_le_add hn hm, ran.append done⟩

theorem TraceWithin.widen (small : TraceWithin step ask a b p pLog) (more : p ≤ q) : TraceWithin step ask a b q pLog := by
  obtain ⟨n, hn, run⟩ := small
  exact ⟨n, hn.trans more, run⟩

theorem trace_single (ran : step a = some b) : TraceWithin step ask a b 1 (ask a).toList := by
  exact ⟨1, le_rfl, by simpa only [List.append_nil] using Trace.next ran (Trace.refl b)⟩

private theorem no_queries_of_iterations {n : Nat} (run : (fun c : Option α => c.bind step)^[n] (some a) = some b) :
    Trace step (fun _ => none) a b n [] := by
  induction n generalizing a with
  | zero =>
    have same : a = b := Option.some.inj run
    subst b
    exact .refl a
  | succ n ih =>
    rw [Function.iterate_succ_apply] at run
    change (fun c : Option α => c.bind step)^[n] (step a) = some b at run
    cases next : step a with
    | none =>
      rw [next, Function.iterate_fixed (f := fun c : Option α => c.bind step) rfl] at run
      cases run
    | some t =>
      rw [next] at run
      exact .next next (ih run)

theorem TraceWithin.of_ordinary_run (run : Nonempty (EvalsToInTime step a (some b) p)) :
    TraceWithin step (fun _ => none) a b p [] := by
  obtain ⟨run⟩ := run
  exact ⟨run.steps, run.steps_le_m, no_queries_of_iterations run.evals_in_steps⟩

theorem TraceWithin.map {nextStep : β → Option β} {nextAsk : β → Option (List Bool)} (image : α → β)
    (preserve : ∀ x y, step x = some y → nextStep (image x) = some (image y))
    (trace : ∀ x y, step x = some y → nextAsk (image x) = ask x) (run : TraceWithin step ask a b p pLog) :
    TraceWithin nextStep nextAsk (image a) (image b) p pLog := by
  obtain ⟨n, hn, ran⟩ := run
  exact ⟨n, hn, ran.map image preserve trace⟩

private theorem trace_of_iterations {n : Nat} (run : (fun c : Option α => c.bind step)^[n] (some a) = some b) :
    ∃ queries, Trace step ask a b n queries := by
  induction n generalizing a with
  | zero =>
    have same : a = b := Option.some.inj run
    subst b
    exact ⟨[], .refl a⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply] at run
    change (fun c : Option α => c.bind step)^[n] (step a) = some b at run
    cases next : step a with
    | none =>
      rw [next, Function.iterate_fixed (f := fun c : Option α => c.bind step) rfl] at run
      cases run
    | some t =>
      rw [next] at run
      obtain ⟨queries, traced⟩ := ih run
      exact ⟨(ask a).toList ++ queries, .next next traced⟩

theorem TraceWithin.of_run (ask : α → Option (List Bool)) (run : Nonempty (EvalsToInTime step a (some b) p)) :
    ∃ queries, TraceWithin step ask a b p queries := by
  obtain ⟨run⟩ := run
  obtain ⟨queries, traced⟩ := trace_of_iterations (ask := ask) run.evals_in_steps
  exact ⟨queries, run.steps, run.steps_le_m, traced⟩

theorem Trace.to_run (trace : Trace step ask a b p pLog) : Nonempty (EvalsToInTime step a (some b) p) := by
  induction trace with
  | refl => exact ⟨⟨⟨0, rfl⟩, le_rfl⟩⟩
  | @next a b c n queries h trace ih =>
    obtain ⟨run⟩ := ih
    exact ⟨EvalsToInTime.trans step 1 n a b (some c) ⟨⟨1, h⟩, le_rfl⟩ run⟩

theorem TraceWithin.to_run (trace : TraceWithin step ask a b p pLog) :
    Nonempty (EvalsToInTime step a (some b) p) := by
  obtain ⟨n, bound, trace⟩ := trace
  obtain ⟨run⟩ := trace.to_run
  exact ⟨⟨run.toEvalsTo, run.steps_le_m.trans bound⟩⟩

/-- The order and multiplicity of queries are determined by the run.
No two completed traces under the same oracle can disagree. -/
theorem Trace.unique_at_halt (first : Trace step ask a b p pLog) (haltFirst : step b = none)
    (second : Trace step ask a c q qLog) (haltSecond : step c = none) :
    b = c ∧ p = q ∧ pLog = qLog := by
  induction first generalizing c q qLog with
  | refl =>
    cases second with
    | refl => exact ⟨rfl, rfl, rfl⟩
    | next h _ => rw [haltFirst] at h; cases h
  | next h rest ih =>
    cases second with
    | refl => rw [haltSecond] at h; cases h
    | next h' rest' =>
      have same := Option.some.inj (h.symm.trans h')
      subst same
      obtain ⟨whereAt, time, queries⟩ := ih haltFirst rest' haltSecond
      subst whereAt
      subst time
      subst queries
      exact ⟨rfl, rfl, rfl⟩

theorem TracedComputesIn.to_computesIn {M : Machine} {language : List Bool → Prop} {time : Polynomial Nat}
    {f : List Bool → List Bool} {batch : List Bool → List (List Bool)}
    (run : TracedComputesIn M (characteristic language) time f batch) :
    ComputesIn M language time f := by
  intro bits
  obtain ⟨c, traced, halt, output⟩ := run bits
  exact ⟨c, traced.to_run, halt, output⟩

theorem ComputesIn.exists_trace {M : Machine} {language : List Bool → Prop} {time : Polynomial Nat}
    {f : List Bool → List Bool} (run : ComputesIn M language time f) :
    ∃ batch, TracedComputesIn M (characteristic language) time f batch := by
  have all : ∀ input, ∃ queries c,
      TraceWithin (M.step (characteristic language)) M.queryAt
        (Turing.initList M.base (input.map M.inputAlphabet.symm)) c (time.eval input.length) queries ∧
      c.l = none ∧ (c.stk M.base.k₁).map M.outputAlphabet = f input := by
    intro bits
    obtain ⟨c, ran, halt, output⟩ := run bits
    obtain ⟨queries, traced⟩ := TraceWithin.of_run M.queryAt ran
    exact ⟨queries, c, traced, halt, output⟩
  classical
  choose trace correct using all
  exact ⟨trace, correct⟩

end NPOracle.BitOracleTime
