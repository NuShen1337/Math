import Theoretical.Tiling.TilingCounterSideTMModel
import Theoretical.Tiling.TilingCounterSideWord

namespace NPOracle.GridTiling.TapeMachine.BinaryClock.SideTM

open Turing StateTransition

private abbrev Runs (a b : Cfg) (n : Nat) := Nonempty (EvalsToInTime machine.step a (some b) n)

private theorem one {a b : Cfg} (h : machine.step a = some b) : Runs a b 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem follow {a b c : Cfg} {m n : Nat} (h : Runs a b m) (g : Runs b c n) : Runs a c (m + n) := by
  obtain ⟨h⟩ := h
  obtain ⟨g⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans machine.step m n a b (some c) h g⟩

private theorem widen {a b : Cfg} {m n : Nat} (run : Runs a b m) (le : m ≤ n) : Runs a b n :=
  run.map fun h => ⟨h.toEvalsTo, h.steps_le_m.trans le⟩

local macro "phase_step" : tactic =>
  `(tactic| simp [machine, TM2.step, TM2.stepAux, ready, configure, instructions, read, pushBit, jump, halt]
    <;> congr <;> funext k <;> cases k <;> rfl)

private theorem seed (s : Tapes) :
    Runs (ready .seed s) (ready .copy { s with digits := true :: s.digits, output := false :: s.output }) 1 :=
  one (by phase_step)

private theorem copy (s : Tapes) (input : List Bool) :
    Runs (ready .copy { s with source := input })
      (ready .place { s with
        source := []
        staging := input.reverse ++ s.staging
        marks := input.reverse ++ s.marks }) (input.length + 1) := by
  induction input generalizing s with
  | nil => exact one (by phase_step)
  | cons b rest ih =>
    have move : Runs (ready .copy { s with source := b :: rest })
        (ready .copy { s with source := rest, staging := b :: s.staging, marks := b :: s.marks }) 1 :=
      one (by cases b <;> phase_step)
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons, Nat.add_comm 1] using
      follow move (ih { s with staging := b :: s.staging, marks := b :: s.marks })

private theorem place (s : Tapes) (reversed : List Bool) :
    Runs (ready .place { s with staging := reversed })
      (ready .next { s with staging := [], digits := true :: (reversed.reverse ++ s.digits) })
      (reversed.length + 1) := by
  induction reversed generalizing s with
  | nil => exact one (by phase_step)
  | cons b rest ih =>
    have move : Runs (ready .place { s with staging := b :: rest })
        (ready .place { s with staging := rest, digits := b :: s.digits }) 1 :=
      one (by cases b <;> phase_step)
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons, Nat.add_comm 1] using follow move (ih { s with digits := b :: s.digits })

private theorem restore (s : Tapes) (count : Nat) :
    Runs (ready .restore { s with borrowed := List.replicate count true })
      (ready .next { s with borrowed := [], digits := List.replicate count true ++ s.digits }) (count + 1) := by
  induction count generalizing s with
  | zero => exact one (by phase_step)
  | succ n ih =>
    have move : Runs (ready .restore { s with borrowed := List.replicate (n + 1) true })
        (ready .restore { s with borrowed := List.replicate n true, digits := true :: s.digits }) 1 :=
      one (by rw [List.replicate_succ]; phase_step)
    have digitsEq : List.replicate (n + 1) true ++ s.digits =
        List.replicate n true ++ true :: s.digits := by
      rw [List.replicate_succ', List.append_assoc]
      rfl
    simpa only [digitsEq, Nat.add_comm 1] using follow move (ih { s with digits := true :: s.digits })

private theorem borrow (s : Tapes) (digits output : List Bool) (count : Nat)
    (decremented : BinaryWord.decrement digits = some output) :
    Runs (ready .borrow { s with digits := digits, borrowed := List.replicate count true })
      (ready .next { s with digits := List.replicate count true ++ output, borrowed := [] })
      (2 * digits.length + count + 1) := by
  induction digits generalizing s output count with
  | nil => simp [BinaryWord.decrement] at decremented
  | cons b rest ih =>
    cases b
    · cases h : BinaryWord.decrement rest with
      | none => simp [BinaryWord.decrement, h] at decremented
      | some lower =>
        have eq : true :: lower = output := by simpa [BinaryWord.decrement, h] using decremented
        subst output
        have move : Runs (ready .borrow { s with digits := false :: rest, borrowed := List.replicate count true })
            (ready .borrow { s with digits := rest, borrowed := List.replicate (count + 1) true }) 1 :=
          one (by rw [List.replicate_succ]; phase_step)
        have run := follow move (ih s lower (count + 1) h)
        have digitsEq : List.replicate count true ++ true :: lower = List.replicate (count + 1) true ++ lower := by
          rw [List.replicate_succ', List.append_assoc]
          rfl
        rw [digitsEq]
        exact widen run (by simp only [List.length_cons]; omega)
    · have eq : false :: rest = output := by simpa [BinaryWord.decrement] using decremented
      subst output
      have move : Runs (ready .borrow { s with digits := true :: rest, borrowed := List.replicate count true })
          (ready .restore { s with digits := false :: rest, borrowed := List.replicate count true }) 1 :=
        one (by phase_step)
      exact widen (follow move (restore { s with digits := false :: rest } count))
        (by simp only [List.length_cons]; omega)

private theorem next (s : Tapes) (digits marks output : List Bool) (settled : settleSide digits marks = some output) :
    Runs (ready .next { s with digits := digits, marks := marks, borrowed := [] })
      (ready .finish { s with digits := output, marks := [], borrowed := [] })
      (marks.length * (2 * digits.length + 2) + 1) := by
  induction marks generalizing s digits output with
  | nil =>
    have eq : digits = output := by simpa [settleSide] using settled
    subst output
    simp only [List.length_nil, Nat.zero_mul, Nat.zero_add]
    exact one (by phase_step)
  | cons b rest ih =>
    cases b
    · have move : Runs (ready .next { s with digits := digits, marks := false :: rest, borrowed := [] })
          (ready .next { s with digits := digits, marks := rest, borrowed := [] }) 1 :=
        one (by phase_step)
      exact widen (follow move (ih s digits output settled)) (by simp only [List.length_cons, Nat.succ_mul]; omega)
    · cases hd : BinaryWord.decrement digits with
      | none => simp [settleSide, hd] at settled
      | some reduced =>
        have move : Runs (ready .next { s with digits := digits, marks := true :: rest, borrowed := [] })
            (ready .borrow { s with digits := digits, marks := rest, borrowed := [] }) 1 :=
          one (by phase_step)
        have decremented := borrow { s with marks := rest } digits reduced 0 hd
        obtain ⟨len, _⟩ := BinaryWord.decrement_some hd
        have remaining : settleSide reduced rest = some output := by simpa [settleSide, hd] using settled
        have finish := ih s reduced output remaining
        have middle := follow move (show Runs _ _ (2 * digits.length + 1) from decremented)
        exact widen (follow middle finish) (by simp only [len, List.length_cons, Nat.succ_mul]; omega)

private theorem finish (s : Tapes) (digits : List Bool) :
    Runs (ready .finish { s with digits := digits })
      (configure none { s with digits := [], output := digits.reverse ++ s.output }) (digits.length + 1) := by
  induction digits generalizing s with
  | nil => exact one (by phase_step)
  | cons b rest ih =>
    have move : Runs (ready .finish { s with digits := b :: rest })
        (ready .finish { s with digits := rest, output := b :: s.output }) 1 := one (by cases b <;> phase_step)
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append, Nat.add_comm 1] using
      follow move (ih { s with output := b :: s.output })

/-- Compute the side for the prescribed payload using actual stack
steps. The output word retains its fixed width, including any leading
zeroes permitted by the source decoder. -/
theorem run_counter_side (bits : List Bool) :
    ∃ word, counterSideWord bits = some word ∧ word.length = bits.length + 3 ∧
      ThresholdEncoding.readNat word = payloadTime bits + 3 ∧
      Nonempty (TM2OutputsInTime machine bits (some word) (timeBound bits.length)) := by
  obtain ⟨word, source, length, number⟩ := counter_side_word_exact bits
  refine ⟨word, source, length, number, ?_⟩
  cases settled : settleSide (initialSideDigits bits) bits.reverse with
  | none => simp [counterSideWord, settled] at source
  | some output =>
    have wordEq : output.reverse ++ [false] = word := by simpa [counterSideWord, settled] using source
    subst word
    let base : Tapes := { output := [false] }
    have beginRun : Runs (ready .seed { source := bits })
        (ready .copy { base with digits := [true], source := bits }) 1 := seed _
    have copied : Runs (ready .copy { base with digits := [true], source := bits })
        (ready .place { base with digits := [true], staging := bits.reverse, marks := bits.reverse })
        (bits.length + 1) := by
      simpa [base] using copy { base with digits := [true] } bits
    have placed : Runs (ready .place { base with digits := [true], staging := bits.reverse, marks := bits.reverse })
        (ready .next { base with marks := bits.reverse, digits := initialSideDigits bits }) (bits.length + 1) := by
      simpa [base, initialSideDigits] using place { base with digits := [true], marks := bits.reverse } bits.reverse
    have done := next base (initialSideDigits bits) bits.reverse output settled
    have clean := finish base output
    have all := follow (follow (follow (follow beginRun copied) placed) done) clean
    have sourceCfg : ready .seed { source := bits } = initList machine bits := by
      unfold ready configure initList
      congr 1
      funext k
      cases k <;> rfl
    have resultCfg : configure none { base with digits := [], output := output.reverse ++ base.output } =
        haltList machine (output.reverse ++ [false]) := by
      unfold configure haltList
      congr 1
      funext k
      cases k <;> rfl
    rw [sourceCfg, resultCfg] at all
    apply widen all
    simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil,
      Nat.zero_add, initialSideDigits, timeBound] at length ⊢
    nlinarith [Nat.zero_le bits.length]

end NPOracle.GridTiling.TapeMachine.BinaryClock.SideTM
