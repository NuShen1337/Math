import Theoretical.Hierarchy.Advice.AdaptiveTapeXorTMModel
import Theoretical.Hierarchy.Advice.AdaptiveSATBlocksModel

namespace NPOracle.AdaptiveTapeXorTM

open Turing StateTransition

private theorem one {a b : Cfg} (h : machine.step a = some b) : RunsIn a b 1 := ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem follow {a b c : Cfg} {m n : Nat} (h : RunsIn a b m) (g : RunsIn b c n) : RunsIn a c (m + n) := by
  obtain ⟨h⟩ := h
  obtain ⟨g⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans machine.step m n a b (some c) h g⟩

local macro "xor_step" : tactic =>
  `(tactic| simp [machine, FinTM2.step, TM2.step, TM2.stepAux, instructions, jump, config, Function.update] <;>
    congr 2 <;> funext k <;> cases k <;> rfl)

private theorem collect_one (a b : Bool) (as bs rev : List Bool) :
    machine.step (config (some .xorBits) (a :: as) (b :: bs) rev []) =
      some (config (some .xorBits) as bs (xor a b :: rev) []) := by xor_step

private theorem collect_end (rev : List Bool) :
    machine.step (config (some .xorBits) [] [] rev []) = some (config (some .restore) [] [] rev []) := by xor_step

private theorem collect (as bs rev : List Bool) (same : as.length = bs.length) :
    RunsIn (config (some .xorBits) as bs rev [])
      (config (some .restore) [] [] ((List.zipWith xor as bs).reverse ++ rev) []) (as.length + 1) := by
  induction as generalizing bs rev with
  | nil =>
    have empty : bs = [] := List.length_eq_zero_iff.mp same.symm
    subst bs
    exact one (collect_end rev)
  | cons a as ih =>
    cases bs with
    | nil => simp at same
    | cons b bs =>
      have tail : as.length = bs.length := by simpa only [List.length_cons, Nat.add_right_cancel_iff] using same
      have steps := follow (one (collect_one a b as bs rev)) (ih bs (xor a b :: rev) tail)
      simpa only [List.zipWith_cons_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        List.length_cons, Nat.add_comm 1 (as.length + 1)] using steps

private theorem restore_one (bit : Bool) (rev out : List Bool) :
    machine.step (config (some .restore) [] [] (bit :: rev) out) =
      some (config (some .restore) [] [] rev (bit :: out)) := by xor_step

private theorem restore_end (out : List Bool) :
    machine.step (config (some .restore) [] [] [] out) = some (config none [] [] [] out) := by xor_step

private theorem restore (rev out : List Bool) :
    RunsIn (config (some .restore) [] [] rev out) (config none [] [] [] (rev.reverse ++ out)) (rev.length + 1) := by
  induction rev generalizing out with
  | nil => exact one (restore_end out)
  | cons bit rev ih =>
    have steps := follow (one (restore_one bit rev out)) (ih (bit :: out))
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (rev.length + 1)] using steps

/-- The machine reads the random tape and its chosen translate in lockstep.
The result retains their original coordinate order. -/
theorem run_xor (tape translate : List Bool) (same : tape.length = translate.length) :
    RunsIn (config (some .xorBits) tape translate [] []) (config none [] [] [] (List.zipWith xor tape translate))
      (2 * (tape.length + 1)) := by
  have first := collect tape translate [] same
  have last := restore (List.zipWith xor tape translate).reverse []
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse, List.length_zipWith, ← same, Nat.min_self] at first last
  simpa only [two_mul] using follow first last

open AdaptiveSATBlocks in
theorem encode_product (a b : Coin) :
    finTwoEquiv (coinCode.symm (a * b)) = xor (finTwoEquiv (coinCode.symm a)) (finTwoEquiv (coinCode.symm b)) := by
  let codec := finTwoEquiv.symm.trans coinCode
  obtain ⟨x, rfl⟩ := codec.surjective a
  obtain ⟨y, rfl⟩ := codec.surjective b
  cases x <;> cases y <;> decide

open AdaptiveSATBlocks in
theorem run_shift {d : Nat} (tape translate : Tape d) :
    RunsIn (config (some .xorBits) (tapeWord tape) (tapeWord translate) [] [])
      (config none [] [] [] (tapeWord (tape * translate))) (2 * (d + 1)) := by
  have same : (tapeWord tape).length = (tapeWord translate).length := by simp [tapeWord]
  have word : List.zipWith xor (tapeWord tape) (tapeWord translate) = tapeWord (tape * translate) := by
    unfold tapeWord
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_zipWith, List.getElem_ofFn]
      exact (encode_product (tape ⟨i, by simpa using hj⟩) (translate ⟨i, by simpa using hj⟩)).symm
  have run := run_xor (tapeWord tape) (tapeWord translate) same
  rw [word] at run
  simpa only [tapeWord, List.length_ofFn] using run

end NPOracle.AdaptiveTapeXorTM
