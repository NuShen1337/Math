import Theoretical.Hierarchy.Field.RawResidueProtocolModel
import Theoretical.Hierarchy.Field.RawResidueQuery
import Theoretical.Hierarchy.Field.BinaryResidueClock
import Theoretical.Hierarchy.Advice.QueryTapeDispatch

namespace NPOracle.OracleDecision

@[simp] theorem eval_map_queries {Q R A : Type} (encode : Q → R) (answer : R → Bool)
    (tree : OracleDecision Q A) : (tree.mapQueries encode).eval answer = tree.eval (answer ∘ encode) := by
  induction tree with
  | result a => rfl
  | ask q next ih => exact ih (answer (encode q))

theorem trace_map_queries {Q R A : Type} (encode : Q → R) (answer : R → Bool)
    (tree : OracleDecision Q A) : (tree.mapQueries encode).trace answer = (tree.trace (answer ∘ encode)).map encode := by
  induction tree with
  | result a => rfl
  | ask q next ih => exact congrArg (encode q :: ·) (ih (answer (encode q)))

end NPOracle.OracleDecision

namespace NPOracle.BinaryResidue

open BinaryIrreducible LocalArithmetization LocalArithmetization.CoordinateCircuit BinarySumCheckField OracleDecision

/-- Evaluation of the raw-bit protocol is exactly the constructed
checker answering its circuit requests via complete standalone words. -/
theorem raw_constructed_decision_eval (cs : List Constraint) (rounds : Nat) (candidate : List Bool → Bool)
    (history : List (Coefficients (width rounds (degreeBound cs))))
    (tape : Fin rounds → Coefficients (width rounds (degreeBound cs)))
    (claim : Coefficients (width rounds (degreeBound cs))) :
    (rawConstructedDecision cs rounds history tape claim).map (fun tree => tree.eval candidate) =
      runConstructedChecker cs rounds (wordParityOracle candidate) history tape claim := by
  unfold rawConstructedDecision runConstructedChecker
  cases checkerModulus rounds (degreeBound cs) <;> simp [encoded_checker_eval, Function.comp_def]
  rfl

theorem raw_checker_trace_count {h : Nat} (modulus : Coefficients h) (cs : List Constraint)
    (nodes : Fin (degreeBound cs + 1) → Coefficients h) (candidate : List Bool → Bool)
    (history : List (Coefficients h)) (rounds : Nat) (tape : Fin rounds → Coefficients h) (claim : Coefficients h) :
    (((encodedCheckerDecision modulus cs nodes history tape claim).mapQueries encodeParityCircuit).trace candidate).length ≤
      rounds * ((degreeBound cs + 1) * h) := by
  rw [trace_map_queries, List.length_map]
  exact encoded_checker_query_count modulus cs nodes (candidate ∘ encodeParityCircuit) history rounds tape claim

private theorem message_queries {h : Nat} (modulus : Coefficients h) (cs : List Constraint)
    (nodes : Fin (degreeBound cs + 1) → Coefficients h) (answer : CircuitQuery → Bool)
    (history : List (Coefficients h)) (remaining : Nat) :
    (encodedMessageDecision modulus cs nodes history remaining).trace answer =
      (List.finRange (degreeBound cs + 1)).flatMap fun j =>
        (List.finRange h).map fun i => ⟨_, compileResidue remaining modulus i cs (history ++ [nodes j])⟩ := by
  simp only [encodedMessageDecision, trace_and_then, trace, List.append_nil, trace_collect]
  apply List.flatMap_congr
  intro j _
  induction List.finRange h with
  | nil => rfl
  | cons i rest ih => simp [ih]

/-- Every raw query, even along an adversarial answer path, is the exact
complete encoding of a compiled coordinate query with at most the
original number of free Boolean positions. -/
theorem raw_checker_trace_shape {h : Nat} (modulus : Coefficients h) (cs : List Constraint)
    (nodes : Fin (degreeBound cs + 1) → Coefficients h) (candidate : List Bool → Bool)
    (history : List (Coefficients h)) (rounds : Nat) (tape : Fin rounds → Coefficients h) (claim : Coefficients h) :
    ∀ word ∈ ((encodedCheckerDecision modulus cs nodes history tape claim).mapQueries encodeParityCircuit).trace candidate,
      ∃ remaining ≤ rounds, ∃ (i : Fin h) (past : List (Coefficients h)),
        word = rawResidueQuery remaining modulus i cs past := by
  rw [trace_map_queries]
  intro word hw
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw
  clear hw
  induction rounds generalizing history claim with
  | zero => simp [encodedCheckerDecision, trace] at hq
  | succ r ih =>
    rw [encodedCheckerDecision, trace_and_then] at hq
    rcases List.mem_append.mp hq with hm | hr
    · rw [message_queries] at hm
      obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hm
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hj
      exact ⟨r, Nat.le_succ r, i, history ++ [nodes j], rfl⟩
    · dsimp only at hr
      split at hr
      · obtain ⟨remaining, hremaining, i, past, he⟩ := ih _ _ _ hr
        exact ⟨remaining, hremaining.trans (Nat.le_succ r), i, past, he⟩
      · simp [trace] at hr

theorem raw_checker_trace_word_bound {h : Nat} (hh : 0 < h) (modulus : Coefficients h)
    [Fact (Irreducible (monicCandidate h modulus))] [DecidableEq (Residue modulus)]
    (e : Coefficients h ≃ Residue modulus) (hmap : ∀ x, e x = quotientValue modulus x)
    (coords : Fin h → Residue modulus →+ ZMod 2) (hspec : ∀ x i, coords i (e x) = x i)
    (cs : List Constraint) (hlocal : ∀ c ∈ cs, c.arity ≤ 3)
    (nodes : Fin (degreeBound cs + 1) → Coefficients h) (candidate : List Bool → Bool)
    (history : List (Coefficients h)) (rounds : Nat) (tape : Fin rounds → Coefficients h) (claim : Coefficients h) :
    ∀ word ∈ ((encodedCheckerDecision modulus cs nodes history tape claim).mapQueries encodeParityCircuit).trace candidate,
      word.length ≤ rawQueryWordBound rounds cs.length h (2 ^ h) := by
  intro word hw
  obtain ⟨r, hr, i, past, rfl⟩ := raw_checker_trace_shape modulus cs nodes candidate history rounds tape claim word hw
  apply (raw_residue_query_length hh r modulus e hmap (coords i) i (fun x => hspec x i) cs hlocal past).trans
  dsimp only [rawQueryWordBound, queryWordBound]
  gcongr

/-- Each complete word on the raw protocol trace can be copied by actual
TM₂ steps to the oracle tape, with the arity included in the transport
clock. -/
theorem raw_checker_query_transport {h : Nat} (hh : 0 < h) (modulus : Coefficients h)
    [Fact (Irreducible (monicCandidate h modulus))] [DecidableEq (Residue modulus)]
    (e : Coefficients h ≃ Residue modulus) (hmap : ∀ x, e x = quotientValue modulus x)
    (coords : Fin h → Residue modulus →+ ZMod 2) (hspec : ∀ x i, coords i (e x) = x i)
    (cs : List Constraint) (hlocal : ∀ c ∈ cs, c.arity ≤ 3)
    (nodes : Fin (degreeBound cs + 1) → Coefficients h) (candidate : List Bool → Bool)
    (history : List (Coefficients h)) (rounds : Nat) (tape : Fin rounds → Coefficients h) (claim : Coefficients h) :
    ∀ word ∈ ((encodedCheckerDecision modulus cs nodes history tape claim).mapQueries encodeParityCircuit).trace candidate,
      Nonempty (StateTransition.EvalsToInTime (QueryTapeDispatch.step candidate) (QueryTapeDispatch.start word)
        (some (.answered (candidate word))) (2 * (rawQueryWordBound rounds cs.length h (2 ^ h) + 1) + 1)) := by
  intro word hw
  have hlen := raw_checker_trace_word_bound hh modulus e hmap coords hspec cs hlocal nodes candidate history rounds tape claim word hw
  obtain ⟨run⟩ := QueryTapeDispatch.dispatch_word_clock candidate word
  exact ⟨⟨run.toEvalsTo, run.steps_le_m.trans (by omega)⟩⟩

end NPOracle.BinaryResidue
