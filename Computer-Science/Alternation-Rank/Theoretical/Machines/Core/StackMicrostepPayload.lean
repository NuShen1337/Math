import Theoretical.Machines.Core.StackMicrostepPayloadModel
import Theoretical.Machines.Core.StackMicrostepCounter
import Theoretical.Tiling.TilingBinaryClockInput

namespace NPOracle.StackMicrostep

open GridTiling GridTiling.TapeMachine GridTiling.TapeWindow
open GridTiling.TapeMachine.BinaryClock (payloadTime payloadNumber)

variable {K Λ σ Choice : Type} {Γ : K → Type}
variable [DecidableEq K] [Fintype Λ] [Fintype Choice] {program : Program Γ Λ σ Choice}
variable {n time : Nat}

private theorem ready_at_cell (c : Config BinaryClock.Control BinaryClock.Symbol n)
    (action : Instruction BinaryClock.Control BinaryClock.Symbol) (i : Fin (n + 1)) :
    counterReady (atCell (c.annotated action) i) = true ↔
      c.projected i = (startConfig (fun _ => BinaryClock.Symbol.blank) .start).projected i := by
  simp only [counterReady, decide_eq_true_eq]
  change project (c.annotated action i) =
    (.blank, if (atCell (c.annotated action) i).left.isNone then some .start else none) ↔ _
  rw [project_annotated]
  by_cases hi : i = 0
  · subst i
    simp [atCell, Config.projected, startConfig]
  · have hpos : 0 < i.val := by
      by_contra no
      exact hi (Fin.ext (by change i.val = 0; omega))
    simp [atCell, Config.projected, startConfig, hi, hpos]

private theorem counter_right (word : List Bool) (space : word.length ≤ n)
    (head : Fin (n + 1)) (act : Instruction BinaryClock.Control BinaryClock.Symbol) (i : Fin (n + 1)) :
    payloadFromRight (atCell ((BinaryClock.clockConfig word .carry head).annotated act) i) = word[i.val]? := by
  by_cases inside : i.val + 1 < n + 1
  · simp only [payloadFromRight, atCell, dite_eq_left inside, Option.bind_some, Config.annotated,
      BinaryClock.clockConfig, BinaryClock.tapeSymbol]
    cases word[i.val]? <;> rfl
  · have empty : word.length ≤ i.val := by have := i.isLt; omega
    simp [payloadFromRight, atCell, inside, List.getElem?_eq_none empty]

omit [Fintype Λ] in
private theorem payload_columns (input : K) (letter : Bool → Γ input) (main : Λ) (r : σ)
    (word : List Bool) (i : Fin (n + 1)) :
    stackColumns (payloadStart input letter main r word).tapes i =
      Function.update (fun _ => none) input (word[i.val]?.map letter) := by
  funext k
  by_cases same : k = input
  · subst k
    simp [stackColumns, payloadStart, List.getElem?_map]
  · simp [stackColumns, payloadStart, Function.update_of_ne same]

omit [Fintype Λ] in
private theorem payload_room (input : K) (letter : Bool → Γ input) (main : Λ) (r : σ)
    (word : List Bool) (room : word.length ≤ n + 1) :
    fitsColumns (payloadStart input letter main r word).tapes n := by
  intro k
  by_cases same : k = input
  · subst k
    simpa [payloadStart] using room
  · simp [payloadStart, Function.update_of_ne same]

omit [DecidableEq K] in
private theorem top_conditions {down : Tiles BinaryClock.Control BinaryClock.Symbol n n} {up : Tableau program n n}
    (accept : σ → Bool) :
    (∀ i, counterTop accept (down 0 i) (up (Fin.last n) i) = true) ↔
      (∀ i, counterReady (down 0 i) = true) ∧
      (∀ i, (up (Fin.last n) i).center.1.current.val.phase = .ready none ∧
        accept (up (Fin.last n) i).center.1.current.val.register = true) := by
  simp only [counterTop, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨fun i => (h i).1.1, fun i => ⟨(h i).1.2, (h i).2⟩⟩
  · rintro ⟨h, a⟩ i
    exact ⟨⟨h i, (a i).1⟩, (a i).2⟩

private theorem bottom_conforms (input : K) (letter : Bool → Γ input) (main : Λ) (r : σ)
    (word : List Bool) (space : word.length ≤ n)
    (head : Fin (n + 1)) (act : Instruction BinaryClock.Control BinaryClock.Symbol) (up : Row program n) :
    (∀ i, counterBottom input letter main r
      (atCell ((BinaryClock.clockConfig word .carry head).annotated act) i) (up i) = true) ↔
      Conforms up (payloadStart input letter main r word) := by
  simp only [counterBottom, decide_eq_true_eq, counter_right word space, Conforms, payload_columns]
  rfl

/-- A fixed square feeds the complete payload to the stack machine and
checks its genuine halted acceptance at the opposite end. -/
theorem payload_stack_trace [Fintype K] [Fintype σ] [∀ k, Fintype (Γ k)]
    (bits : List Bool) (input : K) (letter : Bool → Γ input) (main : Λ) (r : σ) (accept : σ → Bool)
    (code : Boundary.Tile (CounterStackTile program) ≃ Fin (Fintype.card (Boundary.Tile (CounterStackTile program)))) :
    let n := payloadTime bits
    FullTiling (payloadInput n input letter main r accept code).grid ↔
      ∃ states : Fin (n + 1) → State Γ Λ σ, FittedTrace program n states ∧
        states 0 = payloadStart input letter main r (bits ++ [true]) ∧
        (states (Fin.last n)).control.phase = .ready none ∧ accept (states (Fin.last n)).control.register = true := by
  let n := payloadTime bits
  let word := bits ++ [true]
  let k := payloadNumber bits
  have when : n = BinaryClock.elapsed k := rfl
  have room : k + 1 ≤ n := (by omega : k + 1 ≤ 2 * k + 1).trans (BinaryClock.elapsed_bounds k).1
  have digits : BinaryClock.digitsAfter k = word := BinaryClock.counter_digits_payload bits
  have space : word.length ≤ n := by
    have size := BinaryClock.digitsAfter_length k
    rw [digits] at size
    omega
  have execution : BinaryClock.ClockRun (⟨fun _ => .blank, .start, 0⟩ : Config BinaryClock.Control BinaryClock.Symbol n) n
      (BinaryClock.clockConfig (BinaryClock.digitsAfter k) .carry (BinaryClock.clockHead 1 (by omega))) :=
    BinaryClock.actual_counter k room
  obtain ⟨count, counted, fromStart, final⟩ := execution.to_tableau_run
  have countFirst : count 0 = startConfig (fun _ => .blank) .start := fromStart
  have countLast : count (Fin.last n) = BinaryClock.clockConfig word .carry (BinaryClock.clockHead 1 (by omega)) := by
    simpa only [digits] using final
  change FullTiling (counterStackInput n (counterTop accept) (counterBottom input letter main r) code).grid ↔ _
  rw [counter_stack_view]
  constructor
  · rintro ⟨down, up, downValid, upValid, top, bottom⟩
    obtain ⟨other, acts, countedOther, rfl⟩ := tableau_extract _ _ downValid
    obtain ⟨counterTop, stackTop⟩ :=
      (top_conditions (down := fun t => atCell ((other t).annotated (acts t))) (up := up) accept).mp top
    have sameStart : other 0 = startConfig (fun _ => .blank) .start :=
      projected_injective (funext fun i => (ready_at_cell _ _ i).mp (counterTop i))
    have same := BinaryClock.run_unique other count countedOther counted (sameStart.trans countFirst.symm)
    subst other
    change (∀ i : Fin (n + 1), counterBottom input letter main r
      (atCell ((count (Fin.last n)).annotated (acts (Fin.last n))) i) (up 0 i) = true) at bottom
    rw [countLast] at bottom
    have first := (bottom_conforms input letter main r word space _ _ _).mp bottom
    obtain ⟨states, traced, initial, reflects⟩ :=
      decode_tableau upValid first (payload_room input letter main r word (space.trans (Nat.le_succ _)))
    have appears := (reflects (Fin.last n) 0).1
    refine ⟨states, traced, initial, ?_, ?_⟩
    · exact (congrArg Control.phase appears).symm.trans (stackTop 0).1
    · rw [← congrArg Control.register appears]
      exact (stackTop 0).2
  · rintro ⟨states, traced, initial, halted, accepted⟩
    have startSupport : (states 0).control.phase.supported program := by
      rw [initial]
      trivial
    obtain ⟨up, upValid, reflects⟩ := encode_tableau states traced startSupport halted
    obtain ⟨acts, downValid⟩ := tableau_of_run _ count counted
    refine ⟨fun t => atCell ((count t).annotated (acts t)), up, downValid, upValid, ?_, ?_⟩
    · apply (top_conditions (down := fun t => atCell ((count t).annotated (acts t))) (up := up) accept).mpr
      refine ⟨?_, ?_⟩
      · intro i
        apply (ready_at_cell _ _ i).mpr
        rw [countFirst]
      · intro i
        have h := (reflects (Fin.last n) i).1
        exact ⟨(congrArg Control.phase h).trans halted, (congrArg (accept ∘ Control.register) h).trans accepted⟩
    · have agrees := reflects 0
      rw [initial] at agrees
      intro i
      change counterBottom input letter main r (atCell ((count (Fin.last n)).annotated (acts (Fin.last n))) i) (up 0 i) = true
      rw [countLast]
      exact (bottom_conforms input letter main r word space _ _ _).mpr agrees i

end NPOracle.StackMicrostep
