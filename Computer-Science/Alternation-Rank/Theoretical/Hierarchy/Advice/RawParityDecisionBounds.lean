import Theoretical.Hierarchy.Advice.RawParityDecisionBoundsModel
import Theoretical.Hierarchy.Advice.RawParityDecision
import Theoretical.Hierarchy.Field.ConstructedResidueChecker
import Theoretical.Hierarchy.Field.GateArithmetization

namespace NPOracle.BinaryResidue

open BinaryIrreducible LocalArithmetization LocalArithmetization.BoundedFanInCompiler
  LocalArithmetization.CoordinateCircuit BinarySumCheckField OracleDecision

private theorem formula_nodes_le_code {n : Nat} (C : BooleanCircuit n) :
    C.formulaNodes ≤ (ActualRankEncoding.encodeCircuit C).length := by
  unfold BooleanCircuit.formulaNodes ActualRankEncoding.encodeCircuit ActualRankEncoding.encodeFields
  simp only [List.length_append, List.length_flatMap]
  have hsum (gates : List (Fin C.gateCount)) :
      (gates.map fun i => (C.gate i).size).sum ≤
        (gates.map fun i => (ThresholdEncoding.encodeFormula (C.gate i)).length).sum := by
    induction gates with
    | nil => rfl
    | cons i rest ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (ThresholdEncoding.formula_lengths (C.gate i)).1.le ih
  exact (hsum _).trans (Nat.le_add_left _ _)

private theorem with_no_fixed_formula_nodes {n : Nat} (C : BooleanCircuit n) :
    (withNoFixedInputs C).formulaNodes = C.formulaNodes := by
  have hcast (m : Nat) (h : n = m) : (h ▸ C : BooleanCircuit m).formulaNodes = C.formulaNodes := by
    subst m
    rfl
  exact hcast _ _

theorem read_arity_nodes_le {word : List Bool} {q : CircuitQuery} (hq : readParityCircuit word = some q) :
    q.1 ≤ word.length ∧ (withNoFixedInputs q.2).formulaNodes ≤ word.length := by
  rw [← encode_parity_circuit_of_read hq, encodeParityCircuit, List.length_append, ThresholdEncoding.unary_length,
    with_no_fixed_formula_nodes]
  exact ⟨by omega, (formula_nodes_le_code q.2).trans (Nat.le_add_left _ _)⟩

theorem width_pow_bound (r D : Nat) : 2 ^ width r D ≤ 2 * target r D := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (width_pos r D))
  have hlt : k < (target r D).size := by change k < width r D; omega
  rw [hk, pow_succ]
  have hp := Nat.lt_size.mp hlt
  omega

theorem width_le_pow (h : Nat) : h ≤ 2 ^ h := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [pow_succ]
    have hp : 0 < (2 : Nat) ^ h := by positivity
    omega

private theorem gate_constraints_local {n : Nat} (C : GateCircuit n) : ∀ c ∈ C.constraints, c.arity ≤ 3 := by
  intro c hc
  rw [GateCircuit.constraints, List.mem_append] at hc
  rcases hc with hc | hc
  · obtain ⟨i, hi⟩ := List.mem_ofFn.mp hc
    rw [← hi]
    cases C.gate i <;> simp [Gate.constraint, pinConstraint, unaryConstraint, binaryConstraint]
  · simp only [List.mem_singleton] at hc
    rw [hc]
    simp [pinConstraint]

/-- Both resource bounds depend only on the length of the raw input,
including the initial request and every subsequent query on arbitrary
candidate answers. -/
theorem check_word_parity_decision_query_bounds (word : List Bool) (candidate : List Bool → Bool) :
    ∀ tape : WordCheckerTape word,
      let words := (checkWordParityDecision word tape).trace candidate
      words.length ≤ wordParityQueryCountBound word.length ∧
        ∀ query ∈ words, query.length ≤ wordParityQueryLengthBound word.length := by
  simp only [WordCheckerTape, checkWordParityDecision]
  generalize hp : readParityCircuit word = parsed
  cases parsed with
  | none =>
    intro _
    simp only [checkParsedWordDecision, trace, List.length_cons, List.length_nil, Nat.zero_add, List.mem_singleton, forall_eq]
    exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  | some q =>
    let C := lowerCircuit (withNoFixedInputs q.2)
    let cs := C.constraints
    let rounds := gateCheckerRounds C
    let D := degreeBound cs
    let h := width rounds D
    let reply := candidate ∘ redirectChallengeWord word (encodeParityCircuit ⟨_, C.toCircuit⟩)
    intro tape
    obtain ⟨modulus, hm, hirr, _, _⟩ := checker_modulus_and_nodes rounds D
    let : Fact (Irreducible (monicCandidate h modulus)) := ⟨hirr⟩
    let : DecidableEq (Residue modulus) := Classical.decEq _
    obtain ⟨e, coords, hmap, hspec⟩ := quotient_coordinates_exist modulus
    let nodes := selectNonzeroNodes h D
    let claim : Coefficients h := if candidate word then oneCoeffs _ else fun _ => 0
    let core := (encodedCheckerDecision modulus cs nodes [] tape claim).mapQueries encodeParityCircuit
    have hcore : rawConstructedDecision cs rounds [] tape claim = some core := by
      unfold rawConstructedDecision
      rw [hm]
      rfl
    have htrace : (checkParsedWordDecision word (some q) tape).trace candidate =
        word :: (core.trace reply).map (redirectChallengeWord word (encodeParityCircuit ⟨_, C.toCircuit⟩)) := by
      unfold checkParsedWordDecision
      rw [trace, show rawConstructedDecision C.constraints (gateCheckerRounds C) [] tape claim = some core from hcore]
      simp only [Option.map_some, Option.getD_some, trace_map_queries]
      rfl
    rw [htrace]
    obtain ⟨harity, hnodes⟩ := read_arity_nodes_le hp
    have hgates : C.gateCount ≤ 3 * word.length := (lower_circuit_gate_count _).trans (Nat.mul_le_mul_left _ hnodes)
    have hrounds : rounds ≤ 4 * word.length := by
      change q.1 + C.gateCount ≤ _
      omega
    have hconstraints : cs.length ≤ 3 * word.length + 1 := by
      simp [cs, GateCircuit.constraints, hgates]
    have hdegree : D ≤ 9 * word.length + 1 := by
      have hc := C.gate_constraint_degree_bound
      change D ≤ 3 * C.gateCount + 1 at hc
      omega
    have hsize : 2 ^ h ≤ wordParityFieldCap word.length := by
      apply (width_pow_bound rounds D).trans
      unfold wordParityFieldCap target
      gcongr
    have hwidth : h ≤ wordParityFieldCap word.length := (width_le_pow h).trans hsize
    constructor
    · have hc := raw_checker_trace_count modulus cs nodes reply [] rounds tape claim
      change (core.trace reply).length ≤ rounds * ((D + 1) * h) at hc
      simp only [List.length_cons, List.length_map, wordParityQueryCountBound]
      apply (Nat.add_le_add_right hc 1).trans
      rw [Nat.add_comm _ 1]
      exact Nat.add_le_add_left (Nat.mul_le_mul hrounds (Nat.mul_le_mul (by omega) hwidth)) 1
    · intro query hquery
      rcases List.mem_cons.mp hquery with rfl | ht
      · exact Nat.le_add_right _ _
      obtain ⟨raw, hraw, rfl⟩ := List.mem_map.mp ht
      unfold redirectChallengeWord
      split
      · exact Nat.le_add_right _ _
      · have hb := raw_checker_trace_word_bound (width_pos rounds D) modulus e hmap coords hspec cs
          (gate_constraints_local C) nodes reply [] rounds tape claim raw hraw
        apply hb.trans
        refine le_trans ?_ (Nat.le_add_left _ _)
        simp only [rawQueryWordBound, queryWordBound]
        gcongr

end NPOracle.BinaryResidue
