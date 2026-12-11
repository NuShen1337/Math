import Theoretical.Tiling.TilingBinaryClockRunModel
import Theoretical.Tiling.TilingBinaryClockStep
import Theoretical.Tiling.TilingMachineTableauModel

namespace NPOracle.GridTiling.TapeMachine.BinaryClock

variable {n : Nat}

theorem ClockRun.follow {a b c : Config Control Symbol n} {p q : Nat}
    (first : ClockRun a p b) (second : ClockRun b q c) : ClockRun a (p + q) c := by
  induction first with
  | refl => simpa only [Nat.zero_add] using second
  | @move x y z steps one later ih =>
    simpa only [Nat.add_right_comm steps 1 q] using ClockRun.move one (ih second)

theorem ClockRun.single {a b : Config Control Symbol n} (one : step AcceptsAction a b) :
    ClockRun a 1 b := .move one (.refl b)

private theorem carry_ones (k : Nat) (pre rest : List Bool) (fit : pre.length + k + 1 ≤ n) :
    ClockRun (clockConfig (pre ++ List.replicate k true ++ rest) .carry
      (clockHead (pre.length + 1) (by omega))) k
      (clockConfig (pre ++ List.replicate k false ++ rest) .carry
        (clockHead (pre.length + k + 1) fit)) := by
  induction k generalizing pre with
  | zero => exact ClockRun.refl _
  | succ k ih =>
    let written := pre ++ [false]
    have nextFit : pre.length + 2 ≤ n := by omega
    have allFit : written.length + k + 1 ≤ n := by simp [written]; omega
    have one := carry_one pre (List.replicate k true ++ rest)
      (clockHead (pre.length + 1) (by omega)) (clockHead (pre.length + 2) nextFit) rfl rfl
    have later := ih written allFit
    have combined := ClockRun.move one (show ClockRun
      (clockConfig (pre ++ false :: (List.replicate k true ++ rest)) .carry
        (clockHead (pre.length + 2) nextFit)) k _ from by
          simpa [written, clockHead, List.append_assoc, Nat.add_assoc] using later)
    simpa [List.replicate_succ, List.append_assoc, clockHead, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using combined

private theorem rewind_to_marker (bits : List Bool) (k : Nat) (fits : k ≤ n) (digits : k ≤ bits.length) :
    ClockRun (clockConfig bits .rewind (clockHead k fits)) k (clockConfig bits .rewind 0) := by
  induction k with
  | zero => exact ClockRun.refl _
  | succ k ih =>
    have know : ∃ b, tapeSymbol bits (clockHead (k + 1) fits).val = .digit b := by
      have h : k < bits.length := by omega
      exact ⟨bits[k], by simp [clockHead, tapeSymbol, List.getElem?_eq_getElem h]⟩
    exact .move (rewind_digit bits _ _ know rfl) (ih (by omega) (by omega))

private theorem carry_split (bits : List Bool) :
    ∃ rest : List Bool, (rest = [] ∨ ∃ tail, rest = false :: tail) ∧
      bits = List.replicate (carryLength bits) true ++ rest ∧
      increment bits = List.replicate (carryLength bits) false ++ true :: rest.drop 1 := by
  induction bits with
  | nil => exact ⟨[], Or.inl rfl, rfl, rfl⟩
  | cons b bits ih =>
    cases b
    · exact ⟨false :: bits, Or.inr ⟨bits, rfl⟩, rfl, rfl⟩
    · obtain ⟨rest, form, old, new⟩ := ih
      refine ⟨rest, form, ?_, ?_⟩
      · simpa only [carryLength, Nat.add_comm 1, List.replicate_succ, List.cons_append] using
          congrArg (true :: ·) old
      · simpa only [increment, carryLength, Nat.add_comm 1, List.replicate_succ, List.cons_append] using
          congrArg (false :: ·) new

/-- One complete counter increment returns to the first digit after
exactly twice the carry length plus two actual local-machine steps. -/
theorem actual_increment (bits : List Bool) (fits : bits.length + 1 ≤ n) :
    ClockRun (clockConfig bits .carry (clockHead (n := n) 1 (by omega))) (incrementTime bits)
      (clockConfig (increment bits) .carry (clockHead 1 (by omega))) := by
  let k := carryLength bits
  obtain ⟨rest, form, old, new⟩ := carry_split bits
  have old' : bits = List.replicate k true ++ rest := old
  have new' : increment bits = List.replicate k false ++ true :: rest.drop 1 := new
  have enough : k + 1 ≤ n := by
    have size := congrArg List.length old'
    simp only [List.length_append, List.length_replicate] at size
    omega
  have rewindFits : k ≤ (increment bits).length := by
    simp [new']
  have carry : ClockRun (clockConfig bits .carry (clockHead 1 (by omega))) k
      (clockConfig (List.replicate k false ++ rest) .carry (clockHead (k + 1) enough)) := by
    have h := carry_ones k [] rest (by simpa using enough : [].length + k + 1 ≤ n)
    simpa [← old', clockHead] using h
  have turn : step AcceptsAction
      (clockConfig (List.replicate k false ++ rest) .carry (clockHead (k + 1) enough))
      (clockConfig (increment bits) .rewind (clockHead k (by omega))) := by
    rcases form with rfl | ⟨tail, rfl⟩
    · have h := finish_on_blank (List.replicate k false) (clockHead (k + 1) enough)
        (clockHead k (by omega)) (by simp [clockHead]) rfl
      simpa [new'] using h
    · have h := finish_on_zero (List.replicate k false) tail (clockHead (k + 1) enough)
        (clockHead k (by omega)) (by simp [clockHead]) rfl
      simpa [new'] using h
  have rewind := rewind_to_marker (n := n) (increment bits) k (by omega) rewindFits
  have back := rewind_marker (increment bits) (clockHead (n := n) 1 (by omega)) rfl
  have combined := ((carry.follow (ClockRun.single turn)).follow rewind).follow (ClockRun.single back)
  convert combined using 1
  simp only [incrementTime]
  change 2 * k + 2 = k + 1 + k + 1
  omega

private theorem increment_length (bits : List Bool) : (increment bits).length ≤ bits.length + 1 := by
  induction bits with
  | nil => simp [increment]
  | cons b bits ih =>
    cases b <;> simp only [increment, List.length_cons] <;> omega

theorem digitsAfter_length (k : Nat) : (digitsAfter k).length ≤ k := by
  induction k with
  | zero => simp [digitsAfter]
  | succ k ih => exact (increment_length (digitsAfter k)).trans (Nat.add_le_add_right ih 1)

/-- Start on a blank tape and perform `k` increments. The final tape
contains the marker, the counter digits, and a blank suffix. -/
theorem actual_counter (k : Nat) (room : k + 1 ≤ n) :
    ClockRun (⟨fun _ => Symbol.blank, .start, 0⟩ : Config Control Symbol n) (elapsed k)
      (clockConfig (digitsAfter k) .carry (clockHead 1 (by omega))) := by
  induction k with
  | zero => exact ClockRun.single (start_counter _ rfl)
  | succ k ih =>
    have size : (digitsAfter k).length + 1 ≤ n := by
      have := digitsAfter_length k
      omega
    exact (ih (by omega)).follow (actual_increment (digitsAfter k) size)

/-- Unfold a counted execution as a row-indexed run, including both endpoints. -/
theorem ClockRun.to_tableau_run {a b : Config Control Symbol n} {k : Nat}
    (h : ClockRun a k b) :
    ∃ states : Fin (k + 1) → Config Control Symbol n,
      Run AcceptsAction states ∧ states 0 = a ∧ states (Fin.last k) = b := by
  induction h with
  | refl c =>
    refine ⟨fun _ => c, ?_, rfl, rfl⟩
    intro t u next
    exact False.elim (by have := u.isLt; omega)
  | @move a b c k first later ih =>
    obtain ⟨states, run, start, finish⟩ := ih
    refine ⟨Fin.cons a states, ?_, Fin.cons_zero _ _, ?_⟩
    · intro t u next
      cases t using Fin.cases with
      | zero =>
        have one : u = (0 : Fin (k + 1)).succ := Fin.ext (by simpa using next.symm)
        subst u
        simpa only [Fin.cons_zero, Fin.cons_succ, start] using first
      | succ t =>
        cases u using Fin.cases with
        | zero => exact False.elim (by simp only [Fin.val_zero, Fin.val_succ] at next; omega)
        | succ u =>
          simp only [Fin.val_succ] at next
          simpa only [Fin.cons_succ] using run t u (by omega)
    · change Fin.cons (α := fun _ => Config Control Symbol n) a states (Fin.last k).succ = _
      rw [Fin.cons_succ, finish]

end NPOracle.GridTiling.TapeMachine.BinaryClock
