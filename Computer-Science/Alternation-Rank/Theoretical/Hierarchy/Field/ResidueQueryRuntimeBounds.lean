import Theoretical.Hierarchy.Field.ResidueQueryRuntimeBoundsModel
import Theoretical.Hierarchy.Field.ResidueQueryRuntime
import Theoretical.Hierarchy.Field.BinaryResidueClock
import Theoretical.Machines.Circuits.CircuitEvalTM

namespace NPOracle.ResidueQueryRuntime

open BinaryResidue BinaryIrreducible LocalArithmetization LocalArithmetization.CoordinateCircuit StateTransition

private theorem compare_nodes_le {h : Nat} (length wire : Nat) (expected : Coefficients h) :
    (compareHistoryCircuit length wire expected).formulaNodes ≤ 1 + 2 * h := by
  simp only [compareHistoryCircuit, BooleanCircuit.formulaNodes, BooleanCircuit.ofFormula, List.finRange_succ]
  change (compareHistoryFormula length wire expected).size ≤ _
  rw [compareHistoryFormula]
  split
  · dsimp only
    exact (UnboundedFormula.size_all_le _ 2 fun i => by cases coefficientBit (expected i) <;> simp).trans
      (by rw [Nat.mul_comm])
  · simp

private theorem compare_invocation_word_bound {h : Nat} (history : List (Coefficients h)) (wire : Nat)
    (expected : Coefficients h) :
    (CircuitEvalTM.encodedCircuit (compareHistoryCircuit history.length wire expected) (historyBits history)).length ≤
      invocationWordBound h history.length := by
  have hl := CircuitEvalTM.encoded_circuit_length (compareHistoryCircuit history.length wire expected) (historyBits history)
  have hg : (compareHistoryCircuit history.length wire expected).gateCount = 1 := rfl
  have hn := compare_nodes_le history.length wire expected
  rw [hg] at hl
  apply hl.trans
  dsimp only [invocationWordBound]
  gcongr

private theorem program_word_bound {h : Nat} (history : List (Coefficients h)) (slots : List (QuerySlot h)) :
    ((historyComparisonJobs history slots).flatMap CircuitEvalTM.Invocation.code).length ≤
      slots.length * invocationWordBound h history.length := by
  rw [historyComparisonJobs, List.length_flatMap, List.map_reverse, List.sum_reverse]
  induction slots with
  | nil => simp
  | cons slot slots ih =>
    cases slot with
    | fixed b =>
      simp only [List.filterMap_cons, compareHistoryJob, List.length_cons, Nat.succ_mul]
      exact ih.trans (Nat.le_add_right _ _)
    | compare wire expected =>
      simp only [List.filterMap_cons, compareHistoryJob, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have h := compare_invocation_word_bound history wire expected
      change (CircuitEvalTM.encodedCircuit (compareHistoryCircuit history.length wire expected) (historyBits history)).length +
        ((slots.filterMap (compareHistoryJob history)).map fun a => a.code.length).sum ≤ _
      omega

private theorem program_pattern_bound {h : Nat} (history : List (Coefficients h)) (slots : List (QuerySlot h)) :
    (historyProgramPattern history.length slots).length ≤ slots.length * (1 + invocationWordBound h history.length) := by
  have length_bound (slot : QuerySlot h) : (match slot with
      | .fixed _ => []
      | .compare wire expected =>
        let C := compareHistoryCircuit history.length wire expected
        HistoryProgramTM.Piece.historyInput :: (CircuitEvalTM.circuitCode C ++
          List.replicate (history.length * h + C.gateCount) CircuitEvalTM.Token.dropWire).map HistoryProgramTM.Piece.literal).length ≤
      1 + invocationWordBound h history.length := by
    cases slot with
    | fixed b => simp
    | compare wire expected =>
      have hl := compare_invocation_word_bound history wire expected
      simp only [CircuitEvalTM.encodedCircuit, List.length_append] at hl
      simp only [List.length_cons, List.length_map, List.length_append]
      omega
  have h : (historyProgramPattern history.length slots).length ≤
      slots.reverse.length * (1 + invocationWordBound h history.length) := by
    unfold historyProgramPattern
    induction slots.reverse with
    | nil => simp
    | cons slot rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      calc
        _ ≤ (1 + invocationWordBound h history.length) + rest.length * (1 + invocationWordBound h history.length) :=
          Nat.add_le_add (length_bound slot) ih
        _ = _ := Nat.add_comm _ _
  simpa using h

/-- A parameterized bound on the composed query-generation machine,
including the runtime invocation stream, comparison evaluation and raw
word emission. Static templates are the machine's supplied input. -/
theorem produce_query_from_history_poly_clock {h : Nat} (hh : 0 < h) (free : Nat)
    (modulus : Coefficients h) [Fact (Irreducible (monicCandidate h modulus))] [DecidableEq (Residue modulus)]
    (e : Coefficients h ≃ Residue modulus) (hmap : ∀ x, e x = quotientValue modulus x)
    (coord : Residue modulus →+ ZMod 2) (i : Fin h) (hspec : ∀ x, coord (e x) = x i)
    (cs : List Constraint) (hlocal : ∀ c ∈ cs, c.arity ≤ 3) (history : List (Coefficients h)) :
    let slots := residueQueryTemplate free modulus i cs history.length
    let bits := List.ofFn (historyBits history)
    let program := historyProgramPattern history.length slots
    let word := ActualRankEncoding.encodeCircuit (compileResidue free modulus i cs history)
    Nonempty (EvalsToInTime machine.step (start program bits (slots.map slotStatus)) (some (final bits word))
      (runtimeClockBound h history.length (queryWordBound free cs.length h (2 ^ h)))) := by
  dsimp only
  let slots := residueQueryTemplate free modulus i cs history.length
  let bits := List.ofFn (historyBits history)
  let pattern := historyProgramPattern history.length slots
  let word := ActualRankEncoding.encodeCircuit (compileResidue free modulus i cs history)
  let cap := queryWordBound free cs.length h (2 ^ h)
  have hcard : (coefficientVectors h).length = 2 ^ h := by
    simpa only [candidates, List.length_map] using candidates_length h
  have hfield : 0 < ((coefficientVectors h).map e).length := by rw [List.length_map, hcard]; positivity
  have hw : word.length ≤ cap := by
    dsimp [word, cap]
    rw [compile_residue_eq hh e hmap coord i hspec]
    simpa only [List.length_map, hcard] using compiled_query_word_length
      ((coefficientVectors h).map e) hfield (residueCode e) coord cs hlocal (history.map e) free
  have hslots : slots.length ≤ cap := by
    have hlen : word.length = slots.length := by
      simpa only [List.length_map] using QueryTemplateTM.fill_length _ _ _
        (fill_residue_query_template free modulus i cs history)
    exact hlen ▸ hw
  have hp : pattern.length ≤ cap * (1 + invocationWordBound h history.length) :=
    (program_pattern_bound history slots).trans (Nat.mul_le_mul_right _ hslots)
  have hstream : (HistoryProgramTM.expand pattern bits).length ≤ cap * invocationWordBound h history.length := by
    rw [expand_history_program]
    exact (program_word_bound history slots).trans (Nat.mul_le_mul_right _ hslots)
  obtain ⟨run⟩ := produce_query_from_history free modulus i cs history
  refine ⟨⟨run.toEvalsTo, run.steps_le_m.trans ?_⟩⟩
  change clock h history.length pattern bits word ≤ runtimeClockBound h history.length cap
  unfold clock runtimeClockBound ResidueQueryMachine.queryMachineClock HistoryProgramTM.clock
  gcongr

end NPOracle.ResidueQueryRuntime
