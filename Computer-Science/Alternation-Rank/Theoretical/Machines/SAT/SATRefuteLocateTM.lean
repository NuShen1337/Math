import Theoretical.Machines.SAT.SATRefuteLocateTMStep
import Theoretical.Machines.SAT.SATClaimScanTM

namespace NPOracle.SATRefuteLocateTM

open Turing StateTransition AdaptiveSATBlocks

private theorem pass_rows (s : Layout) (tapes : AdaptiveSATBlocks.Tapes s) (trace : Transcript s.slots)
    (prior : List (Fin s.copies)) (coins answers : List Bool) (index : Nat) :
    let random := prior.flatMap fun k => tapeWord (tapes k)
    let bits := prior.flatMap fun k => List.ofFn (repeatedTranscript trace k)
    RunsIn (start (random ++ coins) (bits ++ answers) s.coins s.calls (prior.length * s.calls + index))
      (start coins answers s.coins s.calls index) (prior.length * rowTime s.coins s.calls) := by
  induction prior with
  | nil =>
    simp only [List.flatMap_nil, List.nil_append, List.length_nil, Nat.zero_mul, Nat.zero_add]
    exact ⟨⟨⟨0, rfl⟩, le_rfl⟩⟩
  | cons k prior ih =>
    let random := tapeWord (tapes k)
    let bits := List.ofFn (repeatedTranscript trace k)
    let cs := prior.flatMap fun j => tapeWord (tapes j)
    let xs := prior.flatMap fun j => List.ofFn (repeatedTranscript trace j)
    have first := skip_row (cs ++ coins) (xs ++ answers) random bits (prior.length * s.calls + index)
    have rlen : random.length = s.coins := List.length_ofFn
    have blen : bits.length = s.calls := List.length_ofFn
    rw [rlen, blen] at first
    have whole := follow first ih
    have ix : (prior.length + 1) * s.calls + index = s.calls + (prior.length * s.calls + index) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have clock : (prior.length + 1) * rowTime s.coins s.calls =
        rowTime s.coins s.calls + prior.length * rowTime s.coins s.calls := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    simp only [List.flatMap_cons, List.length_cons, List.append_assoc, ix, clock]
    exact whole

/-- A global unary slot index selects one actual coin tape and only the
strict prefix of its own row. The claim is read separately, so neither
the selected bit nor any later bit enters the query history. -/
theorem run_index (s : Layout) (tapes : AdaptiveSATBlocks.Tapes s) (trace : Transcript s.slots) (i : Fin s.slots) :
    let pair := finProdFinEquiv.symm i
    ∃ coins answers left, RunsIn
      (start (AdaptiveSATShiftTM.packed s tapes) (List.ofFn trace) s.coins s.calls i.val)
      (final coins answers (tapeWord (tapes pair.1)) (List.ofFn (repeatedHistory i (history trace i))) left (trace i))
      (timeBound s.copies s.coins s.calls) := by
  let p : Fin s.copies × Fin s.calls := finProdFinEquiv.symm i
  let k := p.1
  let j := p.2
  let indices := List.finRange s.copies
  let prior := indices.take k.val
  let after := indices.drop (k.val + 1)
  let coins := after.flatMap fun c => tapeWord (tapes c)
  let answers := after.flatMap fun c => List.ofFn (repeatedTranscript trace c)
  let bits := List.ofFn (repeatedTranscript trace k)
  let random := tapeWord (tapes k)
  let before := bits.take j.val
  let left := s.calls - (j.val + 1)
  have klt : k.val < indices.length := by simp [indices]
  have bitLength : bits.length = s.calls := List.length_ofFn
  have jlt : j.val < bits.length := by rw [bitLength]; exact j.isLt
  have callEq : repeatedIndex k j = i := finProdFinEquiv.apply_symm_apply i
  have choice : indices[k.val] = k := by simp only [indices, List.getElem_finRange]; exact Fin.ext rfl
  have split : indices = prior ++ k :: after := by
    have h := List.take_append_drop k.val indices
    rw [List.drop_eq_getElem_cons klt, choice] at h
    exact h.symm
  have count : prior.length = k.val := List.length_take_of_le klt.le
  have address : prior.length * s.calls + j.val = i.val := by
    rw [count, Nat.mul_comm, Nat.add_comm]
    exact congrArg Fin.val callEq
  have claim : bits[j.val] = trace i := by
    simp only [bits, List.getElem_ofFn, repeatedTranscript]
    exact congrArg trace callEq
  have splitBits : bits = before ++ trace i :: bits.drop (j.val + 1) := by
    have h := List.take_append_drop j.val bits
    rw [List.drop_eq_getElem_cons jlt, claim] at h
    exact h.symm
  have pass := pass_rows s tapes trace prior (random ++ coins) (bits ++ answers) j.val
  dsimp only at pass
  rw [address] at pass
  have next := take_row coins (bits.drop (j.val + 1) ++ answers) random before left (trace i)
  have bLen : before.length = j.val := List.length_take_of_le jlt.le
  have rLen : random.length = s.coins := List.length_ofFn
  have total : j.val + (left + 1) = s.calls := by unfold left; omega
  have joined : before ++ trace i :: (bits.drop (j.val + 1) ++ answers) = bits ++ answers := by
    rw [← List.cons_append, ← List.append_assoc, ← splitBits]
  rw [joined, rLen, bLen, total] at next
  have run := follow pass next
  have bound : prior.length * rowTime s.coins s.calls + rowTime s.coins j.val ≤ timeBound s.copies s.coins s.calls := by
    have lt : prior.length + 1 ≤ s.copies := count ▸ k.isLt
    have h := Nat.mul_le_mul_right (rowTime s.coins s.calls) lt
    rw [Nat.add_mul, Nat.one_mul] at h
    apply le_trans _ h
    unfold rowTime
    omega
  refine ⟨coins, bits.drop (j.val + 1) ++ answers, left, ?_⟩
  rw [history_is_local_prefix, ← SATClaimScanTM.packed_coins, ← SATClaimScanTM.packed_trace]
  change RunsIn (start (indices.flatMap _) (indices.flatMap _) s.coins s.calls i.val)
    (final coins (bits.drop (j.val + 1) ++ answers) random before left (trace i)) _
  rw [split, List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_cons]
  exact widen run bound

end NPOracle.SATRefuteLocateTM
