import Theoretical.Hierarchy.Field.RawResidueQueryModel
import Theoretical.Hierarchy.Advice.RawParityCircuitChecker
import Theoretical.Hierarchy.Field.ResidueQueryMachine
import Theoretical.Hierarchy.Field.CoordinateCheckerResources

namespace NPOracle.BinaryResidue

open BinaryIrreducible LocalArithmetization LocalArithmetization.CoordinateCircuit StateTransition

private theorem fill_fixed_prefix {h : Nat} (prefixBits : List Bool) (history : List (Coefficients h))
    (slots : List (QuerySlot h)) :
    QueryTemplateTM.fill ((fixedWord prefixBits ++ slots).map slotStatus)
        ((fixedWord prefixBits ++ slots).filterMap (slotComparison history)) =
      (QueryTemplateTM.fill (slots.map slotStatus) (slots.filterMap (slotComparison history))).map (prefixBits ++ ·) := by
  induction prefixBits with
  | nil => simp [fixedWord]
  | cons b rest ih =>
    change (QueryTemplateTM.fill ((fixedWord rest ++ slots).map slotStatus)
      ((fixedWord rest ++ slots).filterMap (slotComparison history))).map (b :: ·) = _
    rw [ih, Option.map_map]
    rfl

theorem fill_raw_residue_template {h : Nat} (free : Nat) (modulus : Coefficients h) (coord : Fin h)
    (cs : List Constraint) (history : List (Coefficients h)) :
    let slots := rawResidueTemplate free modulus coord cs history.length
    QueryTemplateTM.fill (slots.map slotStatus) (slots.filterMap (slotComparison history)) =
      some (rawResidueQuery free modulus coord cs history) := by
  dsimp only [rawResidueTemplate]
  rw [fill_fixed_prefix, fill_residue_query_template]
  rfl

theorem read_raw_residue_query {h : Nat} (free : Nat) (modulus : Coefficients h) (coord : Fin h)
    (cs : List Constraint) (history : List (Coefficients h)) :
    readParityCircuit (rawResidueQuery free modulus coord cs history) =
      some ⟨_, compileResidue free modulus coord cs history⟩ := read_parity_circuit_encode _

/-- The finite query-generation TM₂ emits the whole standalone word.
The time includes both scans of the arity slots as well as the body. -/
theorem produce_raw_residue_query {h : Nat} (free : Nat) (modulus : Coefficients h) (coord : Fin h)
    (cs : List Constraint) (history : List (Coefficients h)) :
    let slots := rawResidueTemplate free modulus coord cs history.length
    let word := rawResidueQuery free modulus coord cs history
    Nonempty (EvalsToInTime ResidueQueryMachine.machine.step
      (ResidueQueryMachine.start ((historyComparisonJobs history slots).flatMap CircuitEvalTM.Invocation.code) (slots.map slotStatus))
      (some (ResidueQueryMachine.final word)) (ResidueQueryMachine.queryMachineClock h history.length word)) :=
  ResidueQueryMachine.run_query_machine history _ _ (fill_raw_residue_template free modulus coord cs history)

theorem raw_residue_query_length {h : Nat} (hh : 0 < h) (free : Nat)
    (modulus : Coefficients h) [Fact (Irreducible (monicCandidate h modulus))] [DecidableEq (Residue modulus)]
    (e : Coefficients h ≃ Residue modulus) (hmap : ∀ x, e x = quotientValue modulus x)
    (coord : Residue modulus →+ ZMod 2) (i : Fin h) (hspec : ∀ x, coord (e x) = x i)
    (cs : List Constraint) (hlocal : ∀ c ∈ cs, c.arity ≤ 3) (history : List (Coefficients h)) :
    (rawResidueQuery free modulus i cs history).length ≤ rawQueryWordBound free cs.length h (2 ^ h) := by
  have hcard : (coefficientVectors h).length = 2 ^ h := by
    simpa only [candidates, List.length_map] using candidates_length h
  have hfield : 0 < ((coefficientVectors h).map e).length := by rw [List.length_map, hcard]; positivity
  have hbody : (ActualRankEncoding.encodeCircuit (compileResidue free modulus i cs history)).length ≤
      queryWordBound free cs.length h (2 ^ h) := by
    rw [compile_residue_eq hh e hmap coord i hspec]
    simpa only [List.length_map, hcard] using compiled_query_word_length
      ((coefficientVectors h).map e) hfield (residueCode e) coord cs hlocal (history.map e) free
  simpa only [rawResidueQuery, encodeParityCircuit, List.length_append, ThresholdEncoding.unary_length,
    rawQueryWordBound] using Nat.add_le_add_left hbody (free + (cs.length + 1) * h + 1)

theorem produce_raw_residue_query_poly_clock {h : Nat} (hh : 0 < h) (free : Nat)
    (modulus : Coefficients h) [Fact (Irreducible (monicCandidate h modulus))] [DecidableEq (Residue modulus)]
    (e : Coefficients h ≃ Residue modulus) (hmap : ∀ x, e x = quotientValue modulus x)
    (coord : Residue modulus →+ ZMod 2) (i : Fin h) (hspec : ∀ x, coord (e x) = x i)
    (cs : List Constraint) (hlocal : ∀ c ∈ cs, c.arity ≤ 3) (history : List (Coefficients h)) :
    let slots := rawResidueTemplate free modulus i cs history.length
    let word := rawResidueQuery free modulus i cs history
    Nonempty (EvalsToInTime ResidueQueryMachine.machine.step
      (ResidueQueryMachine.start ((historyComparisonJobs history slots).flatMap CircuitEvalTM.Invocation.code) (slots.map slotStatus))
      (some (ResidueQueryMachine.final word))
      (rawQueryMachineClockBound h history.length (rawQueryWordBound free cs.length h (2 ^ h)))) := by
  dsimp only
  obtain ⟨run⟩ := produce_raw_residue_query free modulus i cs history
  have hw := raw_residue_query_length hh free modulus e hmap coord i hspec cs hlocal history
  refine ⟨⟨run.toEvalsTo, run.steps_le_m.trans ?_⟩⟩
  dsimp only [ResidueQueryMachine.queryMachineClock, rawQueryMachineClockBound]
  gcongr

end NPOracle.BinaryResidue
