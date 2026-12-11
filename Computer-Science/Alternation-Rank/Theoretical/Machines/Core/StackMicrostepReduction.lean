import Theoretical.Machines.Core.StackMicrostepTrace
import Theoretical.Machines.Core.StackMicrostepPayload
import Theoretical.Tiling.TilingCounterInputTM

namespace NPOracle.StackMicrostep

open Turing GridTiling NondeterministicTime
open GridTiling.TapeMachine.BinaryClock (payloadTime counter_side_word_exact)
open GridTiling.TapeMachine.BinaryClock.CounterInputTM (inputWord input_word_polynomial side_change read_header)

variable {K Λ σ Choice : Type} {Γ : K → Type}
variable [DecidableEq K] [Fintype Λ] [Fintype Choice] {program : Program Γ Λ σ Choice}

/-- Compile a fixed stack program's tiling instances from raw payloads.
The bit string has a constant rule table and a uniformly computed side. -/
theorem payload_polynomial_reduction [Fintype K] [Fintype σ] [∀ k, Fintype (Γ k)]
    (input : K) (letter : Bool → Γ input) (main : Λ) (r : σ) (accept : σ → Bool)
    (code : Boundary.Tile (CounterStackTile program) ≃ Fin (Fintype.card (Boundary.Tile (CounterStackTile program)))) :
    let header := payloadInput 0 input letter main r accept code
    Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) id (inputWord header)) ∧
      ∀ bits, let n := payloadTime bits
        TilingLanguage (inputWord header bits) ↔
        ∃ states : Fin (n + 1) → State Γ Λ σ, FittedTrace program n states ∧
          states 0 = payloadStart input letter main r (bits ++ [true]) ∧
          (states (Fin.last n)).control.phase = .ready none ∧ accept (states (Fin.last n)).control.register = true := by
  let header := payloadInput 0 input letter main r accept code
  refine ⟨input_word_polynomial header, fun bits => ?_⟩
  obtain ⟨side, encoded, _, size⟩ := counter_side_word_exact bits
  have fields : { header with side := payloadTime bits + 3 } =
      payloadInput (payloadTime bits) input letter main r accept code := by
    simp only [header, payloadInput, counterStackInput, side_change]
  have decoded : readTilingInput (inputWord header bits) =
      some (payloadInput (payloadTime bits) input letter main r accept code) := by
    simp only [inputWord, encoded, Option.getD_some, read_header, size, fields]
  have sound : TilingLanguage (inputWord header bits) ↔
      FullTiling (payloadInput (payloadTime bits) input letter main r accept code).grid := by
    simp only [TilingLanguage, decoded, Option.some.injEq, exists_eq_left']
  exact sound.trans (payload_stack_trace bits input letter main r accept code)

omit [Fintype Λ] [Fintype Choice] in
/-- A fitted accepting tableau implies a genuine accepting TM₂ run.
The macro-step count is at most the number of tableau transitions. -/
theorem payload_trace_sound (input : K) (letter : Bool → Γ input) (main : Λ) (r : σ) (accept : σ → Bool)
    (word : List Bool) {n time : Nat} {states : Fin (time + 1) → State Γ Λ σ}
    (traced : FittedTrace program n states) (first : states 0 = payloadStart input letter main r word)
    (halt : (states (Fin.last time)).control.phase = .ready none) (yes : accept (states (Fin.last time)).control.register = true) :
    ∃ finish ticks, Run (fun c => TM2.step (program c)) (payloadStart input letter main r word).collapse ticks finish ∧
      ticks ≤ time ∧ finish.l = none ∧ accept finish.var = true := by
  have sequence := run_of_trace traced
  rw [first] at sequence
  obtain ⟨ticks, le, executed⟩ := collapse_run program sequence
  refine ⟨(states (Fin.last time)).collapse, ticks, executed, le, ?_, ?_⟩
  · simp only [State.collapse, halt]
  · simpa only [State.collapse, halt] using yes

/-- A genuine accepting run fits the square whenever its microstep
clock and initial stack width fit. It can then be padded at the halted
configuration to the square's exact time. -/
theorem payload_trace_complete (input : K) (letter : Bool → Γ input) (main : Λ) (r : σ)
    (word : List Bool) {n ticks : Nat} {finish : TM2.Cfg Γ Λ σ}
    (run : Run (fun c => TM2.step (program c)) (payloadStart input letter main r word).collapse ticks finish)
    (halt : finish.l = none) (time : ticks * instructionClock program ≤ n)
    (space : word.length + ticks * instructionClock program ≤ n + 1) :
    ∃ states : Fin (n + 1) → State Γ Λ σ, FittedTrace program n states ∧
      states 0 = payloadStart input letter main r word ∧ states (Fin.last n) = State.ofTM2 finish := by
  let start := payloadStart input letter main r word
  have it : State.ofTM2 start.collapse = start := rfl
  obtain ⟨elapsed, bound, traced⟩ := compile_run program run
  rw [it] at traced
  have limit : ∀ k, (start.tapes k).length ≤ word.length := by
    intro k
    by_cases same : k = input
    · subst k
      simp [start, payloadStart]
    · simp [start, payloadStart, Function.update_of_ne same]
  obtain ⟨states, origin, endState, growth, transitions⟩ := trace_of_run traced word.length limit
  have fitted : FittedTrace program n states := ⟨fun i k =>
    (growth i k).trans (by have := i.isLt; omega), transitions⟩
  have stay : transition program none (states (Fin.last elapsed)) = some (states (Fin.last elapsed)) := by
    rw [endState]
    exact halted_stutter program finish halt
  obtain ⟨padded, good, first, last⟩ := pad_trace fitted (bound.trans time) stay
  exact ⟨padded, good, first.trans origin, last.trans endState⟩

end NPOracle.StackMicrostep
