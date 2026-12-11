import Theoretical.Hierarchy.Advice.AdaptiveSATBlocksModel

namespace NPOracle.AdaptiveSATBlocks

private theorem readTable_onto (m n : Nat) : Function.Surjective (@readTable m n) := by
  intro rows
  refine ⟨fun i => rows (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2, ?_⟩
  funext i j
  simp [readTable]

private theorem readPair_onto (m n : Nat) : Function.Surjective (@readPair m n) := by
  rintro ⟨left, right⟩
  refine ⟨Fin.addCases left right, ?_⟩
  simp [readPair]

private theorem readTapes_onto (s : Layout) : Function.Surjective (readTapes s) := by
  intro tape
  obtain ⟨word, exactWord⟩ := readTable_onto s.copies s.coins
    (fun i j => finTwoEquiv (coinCode.symm (tape i j)))
  refine ⟨word, ?_⟩
  funext i j
  unfold readTapes
  rw [exactWord, finTwoEquiv.symm_apply_apply, coinCode.apply_symm_apply]

theorem readShifts_onto (s : Layout) : Function.Surjective (readShifts s) := by
  intro shifts
  let rows j := Classical.choose (readTapes_onto s (shifts j))
  have exactRow j : readTapes s (rows j) = shifts j := Classical.choose_spec (readTapes_onto s (shifts j))
  obtain ⟨word, exactWord⟩ := readTable_onto s.shifts s.tapeSize rows
  exact ⟨word, by funext j; simp only [readShifts, exactWord, exactRow]⟩

theorem readUniversal_onto (s : Layout) : Function.Surjective (readUniversal s) := by
  rintro ⟨tape, traces, witnesses⟩
  obtain ⟨tapeWord, tapeExact⟩ := readTapes_onto s tape
  obtain ⟨traceWord, traceExact⟩ := readTable_onto s.shifts s.slots traces
  let rows j := Classical.choose (readTable_onto s.slots s.witness (witnesses j))
  have exactRow j : readTable (rows j) = witnesses j := Classical.choose_spec (readTable_onto s.slots s.witness (witnesses j))
  obtain ⟨witnessWord, witnessExact⟩ := readTable_onto s.shifts (s.slots * s.witness) rows
  obtain ⟨rest, restExact⟩ := readPair_onto (s.shifts * s.slots) (s.shifts * (s.slots * s.witness)) (traceWord, witnessWord)
  obtain ⟨word, wordExact⟩ := readPair_onto s.tapeSize (s.shifts * s.slots + s.shifts * (s.slots * s.witness)) (tapeWord, rest)
  refine ⟨word, ?_⟩
  simp only [readUniversal, wordExact, restExact, tapeExact, traceExact, witnessExact, exactRow]

private theorem selected_single {n : Nat} (i : Fin n) : selected (fun j => decide (j = i)) = some i := by
  unfold selected
  cases found : (List.finRange n).find? (fun j => decide (j = i)) with
  | none =>
    have impossible := (List.find?_eq_none.mp found) i (List.mem_finRange i)
    exact False.elim (impossible (by simp))
  | some j =>
    have same : j = i := of_decide_eq_true (List.find?_eq_some_iff_append.mp found).1
    rw [same]

private theorem selected_empty (n : Nat) : selected (fun _ : Fin n => false) = none := by
  simp [selected]

theorem readResponse_onto (s : Layout) : Function.Surjective (readResponse s) := by
  rintro ⟨j, refute⟩
  let mask : Transcript s.shifts := fun i => decide (i = j)
  cases refute with
  | none =>
    obtain ⟨rest, restExact⟩ := readPair_onto s.slots s.witness (fun _ => false, fun _ => false)
    obtain ⟨word, wordExact⟩ := readPair_onto s.shifts (s.slots + s.witness) (mask, rest)
    exact ⟨word, by simp [readResponse, wordExact, restExact, mask, selected_single, selected_empty]⟩
  | some refute =>
    obtain ⟨i, witness⟩ := refute
    obtain ⟨rest, restExact⟩ := readPair_onto s.slots s.witness (fun k => decide (k = i), witness)
    obtain ⟨word, wordExact⟩ := readPair_onto s.shifts (s.slots + s.witness) (mask, rest)
    exact ⟨word, by simp [readResponse, wordExact, restExact, mask, selected_single]⟩

theorem tape_card (d : Nat) : Fintype.card (Tape d) = 2 ^ d := by
  rw [Fintype.card_fun, Fintype.card_fin, ← Fintype.card_congr coinCode, Fintype.card_fin]

end NPOracle.AdaptiveSATBlocks
