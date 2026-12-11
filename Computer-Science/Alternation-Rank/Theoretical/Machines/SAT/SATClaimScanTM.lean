import Theoretical.Machines.SAT.SATClaimScanTMStep
import Theoretical.Hierarchy.Advice.AdaptiveSATShiftTM

namespace NPOracle.SATClaimScanTM

open Turing StateTransition SATQueryCertificate AdaptiveSATBlocks

noncomputable section

private theorem expand {α : Type} {m n : Nat} (f : Fin (m * n) → α) :
    List.ofFn f = (List.ofFn fun i : Fin m => List.ofFn fun j : Fin n => f (repeatedIndex i j)).flatten := by
  rw [List.ofFn_mul]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  apply congrArg f
  apply Fin.ext
  change i.val * n + j.val = j.val + n * i.val
  rw [Nat.mul_comm, Nat.add_comm]

theorem packed_coins (s : Layout) (tapes : AdaptiveSATBlocks.Tapes s) :
    (List.finRange s.copies).flatMap (fun i => tapeWord (tapes i)) = AdaptiveSATShiftTM.packed s tapes := by
  unfold AdaptiveSATShiftTM.packed Layout.tapeSize
  rw [expand (m := s.copies) (n := s.coins)]
  simp only [List.flatMap_def, ← List.ofFn_eq_map, repeatedIndex, Equiv.symm_apply_apply, tapeWord]

theorem packed_trace (s : Layout) (trace : Transcript s.slots) :
    (List.finRange s.copies).flatMap (fun i => List.ofFn (repeatedTranscript trace i)) = List.ofFn trace := by
  rw [List.flatMap_def, ← List.ofFn_eq_map]
  exact (expand trace).symm

private def certRow (s : Layout) (yes : Fin s.slots → Transcript s.witness) (copy : Fin s.copies) :=
  (List.ofFn fun j : Fin s.calls => List.ofFn (yes (repeatedIndex copy j))).flatten

private theorem packed_witness (s : Layout) (table : Transcript (s.slots * s.witness)) :
    (List.finRange s.copies).flatMap (certRow s (readTable table)) = List.ofFn table := by
  rw [AdaptiveSATRowSelect.table_as_rows, expand (m := s.copies) (n := s.calls), List.flatten_flatten,
    List.map_ofFn, List.flatMap_def, ← List.ofFn_eq_map]
  rfl

private def rowFailed (s : Layout) (ok : Fin s.slots → Bool) (copy : Fin s.copies) :=
  !(List.finRange s.calls).all fun j => ok (repeatedIndex copy j)

private theorem any_failed (s : Layout) (ok : Fin s.slots → Bool) :
    (List.finRange s.copies).any (rowFailed s ok) = (!(List.finRange s.slots).all ok) := by
  apply Bool.eq_iff_iff.mpr
  simp only [rowFailed, List.not_all_eq_any_not, List.any_eq_true, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, j, bad⟩
    exact ⟨repeatedIndex i j, bad⟩
  · rintro ⟨k,bad⟩
    obtain ⟨⟨i,j⟩, rfl⟩ := finProdFinEquiv.surjective k
    exact ⟨i, j, bad⟩

private def test (s : Layout) (query : Query s) (tapes : AdaptiveSATBlocks.Tapes s) (trace : Transcript s.slots)
    (yes : Fin s.slots → Transcript s.witness) (i : Fin s.slots) :=
  !(trace i) || verify s query tapes i (history trace i) (yes i)

private theorem run_rows (G : Generator) (coins calls : Polynomial Nat) (word : List Bool) :
    let s := uniformLayout G coins calls word.length
    ∀ (tapes : AdaptiveSATBlocks.Tapes s) (trace : Transcript s.slots) (yes : Fin s.slots → Transcript s.witness)
      (indices : List (Fin s.copies)) (bad : Bool),
    let tapesLeft := indices.flatMap fun i => tapeWord (tapes i)
    let tracesLeft := indices.flatMap fun i => List.ofFn (repeatedTranscript trace i)
    let certsLeft := indices.flatMap (certRow s yes)
    let ok := test s (uniformQuery G coins calls word) tapes trace yes
    RunsIn G (ready G word tapesLeft tracesLeft certsLeft indices.length s.coins s.calls s.witness bad)
      (final G word s.coins s.calls s.witness (bad || indices.any (rowFailed s ok)))
      (indices.length * stepTime s.coins s.calls ((SATClaimRowTM.rowTime G coins calls).eval word.length) + 2) := by
  dsimp only
  intro tapes trace yes indices bad
  let s := uniformLayout G coins calls word.length
  let ok := test s (uniformQuery G coins calls word) tapes trace yes
  let time := (SATClaimRowTM.rowTime G coins calls).eval word.length
  let cost := stepTime s.coins s.calls time
  induction indices generalizing bad with
  | nil =>
    simp only [List.flatMap_nil, List.length_nil, Nat.zero_mul, Nat.zero_add, List.any_nil, Bool.or_false]
    exact run_empty G word s.coins s.calls s.witness bad
  | cons i indices ih =>
    let random := tapeWord (tapes i)
    let bits := List.ofFn (repeatedTranscript trace i)
    let rest := indices.flatMap (certRow s yes)
    let tails := indices.flatMap fun k => tapeWord (tapes k)
    let answers := indices.flatMap fun k => List.ofFn (repeatedTranscript trace k)
    let failed := rowFailed s ok i
    have check := SATClaimRowTM.run_uniform_row G coins calls word tapes trace yes i rest
    have step := run_next G word tails answers (certRow s yes i ++ rest) rest random bits
      indices.length s.witness time bad failed check
    have randomLen : random.length = s.coins := List.length_ofFn
    have bitsLen : bits.length = s.calls := List.length_ofFn
    rw [randomLen, bitsLen] at step
    have total := follow G step (ih (bad || failed))
    have clock : cost + (indices.length * cost + 2) = (indices.length + 1) * cost + 2 := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    simp only [List.flatMap_cons, List.length_cons, List.any_cons, ← Bool.or_assoc]
    rw [← clock]
    exact total

open Polynomial in
theorem eval_scanTime (G : Generator) (coins calls : Polynomial Nat) (length : Nat) :
    let s := uniformLayout G coins calls length
    (scanTime G coins calls).eval length =
      s.copies * stepTime s.coins s.calls ((SATClaimRowTM.rowTime G coins calls).eval length) + 2 := by
  simp only [scanTime, eval_mul, eval_add, eval_C, stepTime, SATRowFeedTM.loadTime, SATRowFeedTM.clearTime,
    Layout.copies, Layout.half, uniformLayout]
  ring

/-- The complete YES-claim test in the three-block matrix. A single
finite machine reads all repetitions from the flat coin word, transcript
and witness table. The clock polynomial is independent of the table. -/
theorem run_scan (G : Generator) (coins calls : Polynomial Nat) (word : List Bool) :
    let s := uniformLayout G coins calls word.length
    ∀ (tapes : AdaptiveSATBlocks.Tapes s) (trace : Transcript s.slots) (table : Transcript (s.slots * s.witness)),
    let ok := fun i => !(trace i) ||
      verify s (uniformQuery G coins calls word) tapes i (history trace i) (readTable table i)
    Nonempty (EvalsToInTime (machine G).step
      (start G word (AdaptiveSATShiftTM.packed s tapes) (List.ofFn trace) (List.ofFn table)
        s.copies s.coins s.calls s.witness)
      (some (final G word s.coins s.calls s.witness (!(List.finRange s.slots).all ok)))
      ((scanTime G coins calls).eval word.length)) := by
  dsimp only
  intro tapes trace table
  let s := uniformLayout G coins calls word.length
  have run := run_rows G coins calls word tapes trace (readTable table) (List.finRange s.copies) false
  dsimp only at run
  rw [packed_coins, packed_trace, packed_witness, List.length_finRange, any_failed, Bool.false_or] at run
  rw [eval_scanTime]
  exact run

end

end NPOracle.SATClaimScanTM
