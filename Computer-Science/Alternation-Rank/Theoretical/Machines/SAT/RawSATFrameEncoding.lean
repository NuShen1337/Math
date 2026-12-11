import Theoretical.Machines.SAT.RawSATBatchOracleTM
import Theoretical.Rank.EncodingConsumption

namespace NPOracle.RawSATBatch

open ThresholdEncoding

private theorem word_blocks_exact {count : Nat} {bits : List Bool} {words : List (List Bool)}
    (h : readWordBlocks count bits = some words) :
    words.length = count ∧ bits = words.flatMap (fun w => unary w.length ++ w) := by
  induction count generalizing bits words with
  | zero =>
    cases bits with
    | nil =>
      have hw : words = [] := (Option.some.inj h).symm
      subst words
      exact ⟨rfl, rfl⟩
    | cons bit rest => cases h
  | succ count ih =>
    cases hr : readUnary bits with
    | none => simp [readWordBlocks, hr] at h
    | some pair =>
      obtain ⟨n, tail⟩ := pair
      by_cases fits : n ≤ tail.length
      · cases hw : readWordBlocks count (tail.drop n) with
        | none => simp [readWordBlocks, hr, fits, hw] at h
        | some rest =>
          have hwords : tail.take n :: rest = words := by simpa only [readWordBlocks, hr, bind, Option.bind_some, fits,
            ite_true, hw, Option.pure_def, Option.some.injEq] using h
          obtain ⟨hcount, htail⟩ := ih hw
          have htake : (tail.take n).length = n := by rw [List.length_take, Nat.min_eq_left fits]
          subst words
          refine ⟨by simp only [List.length_cons, hcount], ?_⟩
          rw [readUnary_prefix hr, List.flatMap_cons, htake, ← htail, List.append_assoc, List.take_append_drop]
        
      · simp [readWordBlocks, hr, fits] at h

/-- Every successfully decoded frame is the unique canonical encoding of
its decoded list, including the leading count and every length field. -/
theorem read_frame_exact {bits : List Bool} {words : List (List Bool)} (h : readFrameWords bits = some words) :
    bits = frameWords words := by
  cases hr : readUnary bits with
  | none => simp [readFrameWords, hr] at h
  | some payload =>
    obtain ⟨count, tail⟩ := payload
    have hl : readWordBlocks count tail = some words := by simpa only [readFrameWords, hr, bind, Option.bind_some] using h
    obtain ⟨hs, ht⟩ := word_blocks_exact hl
    rw [readUnary_prefix hr, frameWords, hs, ht]

private theorem block_clock_exact (words : List (List Bool)) :
    RawSATBatchOracleTM.blockClock words =
      2 * (words.flatMap (fun w => unary w.length ++ w)).length + 4 * words.length := by
  induction words with
  | nil => rfl
  | cons w ws ih =>
    simp only [RawSATBatchOracleTM.blockClock, ih, List.flatMap_cons, List.length_append, unary_length, List.length_cons]
    omega

/-- The dispatcher clock is bounded directly by the number of raw bits.
The frame size already pays for each occurrence and the whole payload. -/
theorem frame_oracle_clock_raw_bits (words : List (List Bool)) :
    RawSATBatchOracleTM.frameClock words ≤ 6 * (frameWords words).length + 1 := by
  rw [RawSATBatchOracleTM.frameClock, block_clock_exact]
  simp only [frameWords, List.length_append, unary_length]
  omega

end NPOracle.RawSATBatch
