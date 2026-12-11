import Theoretical.Machines.BitOracle.BitOracleCountLowBit
import Theoretical.Hierarchy.Advice.RandomQueryBatch
import Paper.CompleteNegative
import Theoretical.Hierarchy.Advice.RawParityCircuitChecker

namespace NPOracle.BitOracleCount

open Turing StateTransition Polynomial BitOracleTime BitOracleReplay BitOracleRepeat BitOracleFinite RawSATBatch

noncomputable section

variable (M : Machine)

open BinaryResidue

private theorem fold_eq {n : Nat} (s : Transcript n) (a : Nat) :
    (List.ofFn s).foldl digit a = a * 2^n + binaryValue s := by
  induction n generalizing a with
  | zero => simp [binaryValue]
  | succ n ih =>
    rw [List.ofFn_succ,List.foldl_cons,ih,binaryValue,pow_succ]
    unfold digit
    cases s 0 <;> simp <;> ring

theorem decode_transcript {n : Nat} (s : Transcript n) : decode (List.ofFn s) = binaryValue s := by
  change (List.ofFn s).foldl digit 0 = _
  rw [fold_eq,Nat.zero_mul,Nat.zero_add]

theorem decode_count (n count : Nat) (fits : count < 2^n) :
    decode (List.ofFn (binaryTranscript n count)) = count := by
  rw [decode_transcript,binaryValue_encode,Nat.mod_eq_of_lt fits]

private theorem indicator_total {Ω : Type} [Fintype Ω] (P : Ω → Prop) :
    (∑ x, indicator (P x) (1 : Nat)) = eventCount Ω P := by
  classical
  unfold indicator eventCount
  rw [Finset.card_eq_sum_ones,Finset.sum_filter]

/-- Both predicates use the complete standalone encoding, including
the arity. An invalid encoding has count zero and parity false. -/
theorem count_to_parity (word : List Bool) :
    (TodaCountLift.exactCount word % 2 == 1) = characteristic parityLanguage word := by
  have eq : characteristic parityLanguage word = wordCircuitParity word := by
    change @decide (wordCircuitParity word = true) (Classical.propDecidable _) = wordCircuitParity word
    cases wordCircuitParity word
    · exact @decide_eq_false _ (Classical.propDecidable _) (by simp)
    · exact @decide_eq_true _ (Classical.propDecidable _) (by simp)
  rw [eq,TodaCountLift.exactCount,wordCircuitParity]
  cases readParityCircuit word with
  | none => rfl
  | some query =>
    change (eventCount (Transcript query.1) (fun x => query.2.eval x = true) % 2 == 1) = circuitParity query.2
    rw [circuitParity,indicator_total]

theorem eventual_parity (h : EventuallyCount) : EventuallyBPPWithSAT parityLanguage := by
  obtain ⟨cut,A,coins,time,works⟩ := h
  refine ⟨cut,lowBit A,coins,lowTime A coins time,fun word large => ?_⟩
  obtain ⟨out,run,err⟩ := works word large
  refine ⟨fun tape => decode (out tape) % 2 == 1,fun tape => low_run A answerBit coins time word tape _ (run tape),?_⟩
  refine (Nat.mul_le_mul_left 3 (eventCount_mono ?_)).trans err
  intro tape wrong success
  apply wrong
  exact (congrArg (fun n : Nat => n % 2 == 1) success).trans (count_to_parity word)

/-- The two computational hypotheses in H1 suffice for every language
with a uniform randomized many-one reduction to circuit parity. -/
theorem parity_reduction (L : List Bool → Prop) (reduction : RandomQuery.RandomReduction L parityLanguage)
    (h : EventuallyCount ∨ EventuallyBPPWithSAT parityLanguage) :
    BPPWithSAT L ∧ ThreeBlockTime.Defines true (characteristic L) ∧ ThreeBlockTime.Defines false (characteristic L) :=
  random_reduction L parityLanguage reduction (h.elim eventual_parity id)

end

end NPOracle.BitOracleCount
