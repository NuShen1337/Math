import Theoretical.Hierarchy.Field.ResidueHistoryCompareTMModel
import Theoretical.Hierarchy.Field.ResidueQueryTemplate
import Theoretical.Machines.Circuits.CircuitEvalTM

namespace NPOracle.BinaryResidue

open Turing StateTransition

private theorem equal_codes_iff_eq {h : Nat} (a b : Coefficients h) : equalCodes a b = true ↔ a = b := by
  simp only [equalCodes, List.all_eq_true, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
    id_eq, decide_eq_true_eq]
  exact ⟨funext, fun h i => congrFun h i⟩

/-- The comparison circuit reads the addressed historical field value
from the packed binary inputs and returns the precise required flag. -/
theorem compare_history_circuit_eval {h : Nat} (history : List (Coefficients h)) (wire : Nat)
    (expected : Coefficients h) :
    (compareHistoryCircuit history.length wire expected).eval (historyBits history) =
      equalCodes (history[wire]?.getD (fun _ => 0)) expected := by
  rw [compareHistoryCircuit, BooleanCircuit.eval_ofFormula, compareHistoryFormula]
  split
  · rename_i hw
    rw [List.getElem?_eq_getElem hw, Option.getD_some]
    apply Bool.eq_iff_iff.mpr
    rw [UnboundedFormula.eval_all, equal_codes_iff_eq]
    have hp (i : Fin h) : (if coefficientBit (expected i) then
        UnboundedFormula.input (finProdFinEquiv (⟨wire, hw⟩, i)) else
        .neg (.input (finProdFinEquiv (⟨wire, hw⟩, i))) : UnboundedFormula (Fin (history.length * h))).eval
        (historyBits history) = true ↔ coefficientBit (history[wire] i) = coefficientBit (expected i) := by
      have hread : historyBits history (finProdFinEquiv (⟨wire, hw⟩, i)) = coefficientBit (history[wire] i) := by
        let readSlot (p : Fin history.length × Fin h) := coefficientBit (history[p.1.val] p.2)
        exact congrArg readSlot (finProdFinEquiv.symm_apply_apply (⟨wire, hw⟩, i))
      cases he : coefficientBit (expected i) <;> simp [hread]
    simp_rw [hp]
    constructor
    · intro he
      funext i
      exact coefficientCode.injective (he i)
    · intro he i
      rw [he]
  · rename_i hw
    rw [List.getElem?_eq_none (Nat.not_lt.mp hw)]
    rfl

private theorem compare_history_nodes {h : Nat} (length wire : Nat) (expected : Coefficients h) :
    (compareHistoryCircuit length wire expected).formulaNodes ≤ 1 + 2 * h := by
  simp only [compareHistoryCircuit, BooleanCircuit.formulaNodes, BooleanCircuit.ofFormula, List.finRange_succ]
  change (compareHistoryFormula length wire expected).size ≤ _
  rw [compareHistoryFormula]
  split
  · have hb : (UnboundedFormula.all (fun i : Fin h =>
        if coefficientBit (expected i) then UnboundedFormula.input (finProdFinEquiv (⟨wire, ‹wire < length›⟩, i)) else
          .neg (.input (finProdFinEquiv (⟨wire, ‹wire < length›⟩, i))))).size ≤ 1 + h * 2 := by
      apply UnboundedFormula.size_all_le
      intro i
      cases coefficientBit (expected i) <;> simp
    simpa only [Nat.mul_comm h 2] using hb
  · simp

private theorem job_time_bound {h : Nat} (history : List (Coefficients h)) (wire : Nat) (expected : Coefficients h) :
    (CircuitEvalTM.Invocation.mk _ (compareHistoryCircuit history.length wire expected) (historyBits history)).time ≤
      historyCompareClock h history.length := by
  unfold CircuitEvalTM.Invocation.time historyCompareClock CircuitEvalTM.circuitTime
  have hg : (compareHistoryCircuit history.length wire expected).gateCount = 1 := rfl
  simp only [hg]
  have hsize := compare_history_nodes history.length wire expected
  gcongr

private theorem compare_job_values {h : Nat} (history : List (Coefficients h)) (slots : List (QuerySlot h)) :
    ((slots.filterMap (compareHistoryJob history)).map CircuitEvalTM.Invocation.value) =
      slots.filterMap (slotComparison history) := by
  induction slots with
  | nil => rfl
  | cons slot rest ih =>
    cases slot with
    | fixed bit => simp [List.filterMap_cons, compareHistoryJob, slotComparison, ih]
    | compare wire value =>
      simp [compareHistoryJob, CircuitEvalTM.Invocation.value, slotComparison, compare_history_circuit_eval, ih]

private theorem compare_job_sum_time {h : Nat} (history : List (Coefficients h)) (slots : List (QuerySlot h)) :
    ((slots.filterMap (compareHistoryJob history)).map CircuitEvalTM.Invocation.time).sum ≤
      slots.length * historyCompareClock h history.length := by
  induction slots with
  | nil => simp
  | cons slot rest ih =>
    cases slot with
    | fixed bit =>
      simp only [List.filterMap_cons, compareHistoryJob, List.length_cons, Nat.succ_mul]
      exact ih.trans (Nat.le_add_right _ _)
    | compare wire value =>
      simp only [List.filterMap_cons, compareHistoryJob, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have htime := job_time_bound history wire value
      omega

/-- The existing finite TM₂ computes the template comparison stream from
packed history inputs, with one bounded circuit evaluation per comparison.
The prepared invocation encoding carries the packed inputs for each job. -/
theorem history_comparisons_tm_clock {h : Nat} (history : List (Coefficients h)) (slots : List (QuerySlot h)) :
    Nonempty (TM2OutputsInTime CircuitEvalTM.machine
      ((historyComparisonJobs history slots).flatMap CircuitEvalTM.Invocation.code)
      (some (slots.filterMap (slotComparison history))) (slots.length * historyCompareClock h history.length + 1)) := by
  have h := CircuitEvalTM.circuit_machine_batch (historyComparisonJobs history slots)
  simp only [historyComparisonJobs, List.map_reverse, List.reverse_reverse, compare_job_values, List.sum_reverse] at h
  obtain ⟨run⟩ := h
  exact ⟨⟨run.toEvalsTo, run.steps_le_m.trans (Nat.add_le_add_right (compare_job_sum_time history slots) 1)⟩⟩

end NPOracle.BinaryResidue
