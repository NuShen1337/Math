import Theoretical.Machines.Core.ClockedLayerThresholdModel
import Theoretical.Machines.Core.ClockedVerifier
import Theoretical.Witness.OrderedLayer
import Paper.CompleteNegative

namespace NPOracle.OracleDiagonal.ClockedLayerThreshold

theorem accepts_marks (q cut : Nat) (O : Oracle) (remaining : Nat) (written : Word)
    (size : written.length + remaining = 4 * q) :
    ClockedVerifier.accepts (step q cut) O (6 * q + 1) (remaining + 1) (.guess remaining written) ↔
      ∃ extra : Word, extra.length = remaining ∧ O (markAddress q cut (written ++ extra)) = true := by
  induction remaining generalizing written with
  | zero =>
    have hlength : (markAddress q cut written).length ≤ 6 * q + 1 := by
      simp [markAddress]
      omega
    simp only [ClockedVerifier.accepts, step, hlength, true_and]
    cases reply : O (markAddress q cut written) <;> simp [reply]
  | succ n ih =>
    have next (b : Bool) := ih (written ++ [b]) (by simp; omega)
    change (ClockedVerifier.accepts (step q cut) O (6 * q + 1) (n + 1) (.guess n (written ++ [true])) ∨
      ClockedVerifier.accepts (step q cut) O (6 * q + 1) (n + 1) (.guess n (written ++ [false]))) ↔ _
    rw [next true, next false]
    constructor
    · rintro (⟨extra, length, answer⟩ | ⟨extra, length, answer⟩)
      · exact ⟨true :: extra, by simp [length], by simpa [List.append_assoc] using answer⟩
      · exact ⟨false :: extra, by simp [length], by simpa [List.append_assoc] using answer⟩
    · rintro ⟨extra, length, answer⟩
      cases extra with
      | nil => simp at length
      | cons bit rest =>
          have len : rest.length = n := by simpa using length
          cases bit with
          | false => exact .inr ⟨rest, len, by simpa [List.append_assoc] using answer⟩
          | true => exact .inl ⟨rest, len, by simpa [List.append_assoc] using answer⟩

private theorem exists_mark (q cut : Nat) (O : Oracle) :
    (∃ bits : Word, bits.length = 4 * q ∧ O (markAddress q cut bits) = true) ↔
      ∃ j : Fin (2 ^ (4 * q)), O (address q (binaryTranscript q (cut - 1))
        (binaryTranscript (4 * q) j.val)) = true := by
  constructor
  · rintro ⟨bits, size, yes⟩
    let mark : Transcript (4 * q) := fun i => bits[i.val]'(by rw [size]; exact i.isLt)
    have mark_bits : List.ofFn mark = bits := by
      apply List.ext_getElem
      · simp [size]
      · intro i left right
        simp [mark]
    refine ⟨⟨binaryValue mark, binary_bound mark⟩, ?_⟩
    simpa [address, encode_binaryValue, mark_bits, markAddress] using yes
  · rintro ⟨j, yes⟩
    exact ⟨List.ofFn (binaryTranscript (4 * q) j.val), by simp, yes⟩

/-- The explicit verifier guesses one mark bit per step and then makes one
base-oracle query. Its answer is the threshold bit used by the classical
bisection, for every oracle and with no promise on the underlying layer. -/
theorem query_answer (q cut : Nat) (O : Oracle) : (query q cut).answer O = layerThreshold q cut O := by
  apply decide_eq_decide.mpr
  rw [query, ClockedVerifier.query_truth]
  by_cases zero : cut = 0
  · simp [initial, zero, ClockedVerifier.accepts, step]
  by_cases inRange : cut < 2 ^ q
  · simpa [initial, zero, inRange, List.nil_append, exists_mark] using
      accepts_marks q cut O (4 * q) [] (by simp)
  · simp [initial, zero, inRange, ClockedVerifier.accepts, step]

private theorem guessed_trace (q cut : Nat) (remaining : Nat) (written : Word) (tests : ClockedVerifier.Tests)
    (member : tests ∈ ClockedVerifier.traces (step q cut) (6 * q + 1) (remaining + 1) (.guess remaining written)) :
    tests.length ≤ 1 := by
  induction remaining generalizing written with
  | zero =>
    by_cases fits : (markAddress q cut written).length ≤ 6 * q + 1
    · simp [ClockedVerifier.traces, step, fits] at member
      simp [member]
    · simp [ClockedVerifier.traces, step, fits] at member
  | succ n ih =>
    change tests ∈ ClockedVerifier.traces (step q cut) (6 * q + 1) (n + 1) (.guess n (written ++ [true])) ++
      ClockedVerifier.traces (step q cut) (6 * q + 1) (n + 1) (.guess n (written ++ [false])) at member
    exact (List.mem_append.mp member).elim (ih _) (ih _)

theorem at_most_one_test (q cut : Nat) (tests : ClockedVerifier.Tests)
    (member : tests ∈ ClockedVerifier.traces (step q cut) (6 * q + 1) (4 * q + 1) (initial q cut)) :
    tests.length ≤ 1 := by
  by_cases zero : cut = 0
  · simp [initial, zero, ClockedVerifier.traces, step] at member
    simp [member]
  by_cases range : cut < 2 ^ q
  · exact guessed_trace q cut (4 * q) [] tests (by simpa only [initial, zero, range, ite_false, ite_true] using member)
  · simp [initial, zero, range, ClockedVerifier.traces, step] at member

end NPOracle.OracleDiagonal.ClockedLayerThreshold
