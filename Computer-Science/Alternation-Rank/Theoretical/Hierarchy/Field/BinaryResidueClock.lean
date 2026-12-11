import Theoretical.Hierarchy.Field.BinaryResidueClockModel
import Theoretical.Hierarchy.Field.BinaryResidueCircuit
import Theoretical.Hierarchy.Field.CoordinateCheckerResources

namespace NPOracle.BinaryResidue

open LocalArithmetization LocalArithmetization.CoordinateCircuit OracleDecision BinaryIrreducible
open StateTransition (EvalsToInTime)

/-- The explicit query tree returns the same bit as the encoded sample
checker for an arbitrary candidate program. -/
theorem encoded_checker_eval {h : Nat} (modulus : Coefficients h) (cs : List Constraint)
    (nodes : Fin (degreeBound cs + 1) → Coefficients h) (answer : CircuitQuery → Bool)
    (history : List (Coefficients h)) (r : Nat) (tape : Fin r → Coefficients h) (claim : Coefficients h) :
    (encodedCheckerDecision modulus cs nodes history tape claim).eval answer =
      passesSamples modulus cs nodes
        (fun past remaining j => queryResidueSample modulus cs (fun n C => answer ⟨n, C⟩) past remaining (nodes j))
        history tape claim := by
  let provide (past : List (Coefficients h)) (remaining : Nat) (j : Fin (degreeBound cs + 1)) :=
    queryResidueSample modulus cs (fun n C => answer ⟨n, C⟩) past remaining (nodes j)
  have hm (past : List (Coefficients h)) (remaining : Nat) :
      (encodedMessageDecision modulus cs nodes past remaining).eval answer = provide past remaining := by
    simp only [encodedMessageDecision, eval_and_then, eval_collect, eval, provide]
    rfl
  change _ = passesSamples modulus cs nodes provide history tape claim
  induction r generalizing history claim with
  | zero => rfl
  | succ r ih =>
    rw [encodedCheckerDecision, eval_and_then, hm, passesSamples]
    dsimp only
    split
    · rename_i hyes
      rw [hyes, Bool.true_and]
      exact ih _ _ _
    · rename_i hno
      rw [Bool.eq_false_iff.mpr hno, Bool.false_and]
      rfl

private theorem encoded_message_trace {h : Nat} (modulus : Coefficients h) (cs : List Constraint)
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

private theorem encoded_message_query_count {h : Nat} (modulus : Coefficients h) (cs : List Constraint)
    (nodes : Fin (degreeBound cs + 1) → Coefficients h) (answer : CircuitQuery → Bool)
    (history : List (Coefficients h)) (remaining : Nat) :
    ((encodedMessageDecision modulus cs nodes history remaining).trace answer).length = (degreeBound cs + 1) * h := by
  rw [encoded_message_trace, List.length_flatMap]
  simp only [List.length_map, List.length_finRange, List.map_const', List.sum_replicate_nat]

/-- The actual encoded checker queries at most `r * (degree + 1) * h`
times on any sequence of oracle answers. -/
theorem encoded_checker_query_count {h : Nat} (modulus : Coefficients h) (cs : List Constraint)
    (nodes : Fin (degreeBound cs + 1) → Coefficients h) (answer : CircuitQuery → Bool)
    (history : List (Coefficients h)) (r : Nat) (tape : Fin r → Coefficients h) (claim : Coefficients h) :
    ((encodedCheckerDecision modulus cs nodes history tape claim).trace answer).length ≤
      r * ((degreeBound cs + 1) * h) := by
  induction r generalizing history claim with
  | zero => simp [encodedCheckerDecision, trace]
  | succ r ih =>
    rw [encodedCheckerDecision, trace_and_then, List.length_append, encoded_message_query_count]
    dsimp only
    split
    · calc
        _ ≤ ((degreeBound cs + 1) * h) + r * ((degreeBound cs + 1) * h) := Nat.add_le_add_left (ih _ _ _) _
        _ = _ := (Nat.add_comm _ _).trans (Nat.succ_mul r _).symm
    · simp [trace, Nat.succ_mul]

private theorem word_bound_mono {x y gates h size : Nat} (he : x ≤ y) :
    queryWordBound x gates h size ≤ queryWordBound y gates h size := by
  simp only [queryWordBound]
  gcongr

/-- Each serialized query in an actual encoded run satisfies the polynomial
word bound, including paths with incorrect earlier replies. -/
theorem encoded_checker_word_bound {h : Nat} (hh : 0 < h) (modulus : Coefficients h)
    [Fact (Irreducible (monicCandidate h modulus))] [DecidableEq (Residue modulus)]
    (e : Coefficients h ≃ Residue modulus) (hmap : ∀ x, e x = quotientValue modulus x)
    (coords : Fin h → Residue modulus →+ ZMod 2) (hspec : ∀ x i, coords i (e x) = x i)
    (cs : List Constraint) (hlocal : ∀ c ∈ cs, c.arity ≤ 3)
    (nodes : Fin (degreeBound cs + 1) → Coefficients h) (answer : CircuitQuery → Bool)
    (history : List (Coefficients h)) (r : Nat) (tape : Fin r → Coefficients h) (claim : Coefficients h) :
    ∀ q ∈ (encodedCheckerDecision modulus cs nodes history tape claim).trace answer,
      (ActualRankEncoding.encodeCircuit q.2).length ≤ queryWordBound r cs.length h (2 ^ h) := by
  have hcard : (coefficientVectors h).length = 2 ^ h := by
    simpa only [candidates, List.length_map] using candidates_length h
  have hfield : 0 < ((coefficientVectors h).map e).length := by rw [List.length_map, hcard]; positivity
  induction r generalizing history claim with
  | zero => simp [encodedCheckerDecision, trace]
  | succ r ih =>
    intro q hq
    rw [encodedCheckerDecision, trace_and_then] at hq
    have hmono := word_bound_mono (gates := cs.length) (h := h) (size := 2 ^ h) (Nat.le_succ r)
    rcases List.mem_append.mp hq with hm | hr
    · rw [encoded_message_trace] at hm
      obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hm
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hj
      simp only [compile_residue_eq hh e hmap (coords i) i (fun x => hspec x i)]
      refine le_trans ?_ hmono
      simpa only [List.length_map, hcard] using compiled_query_word_length ((coefficientVectors h).map e)
        hfield (residueCode e) (coords i) cs hlocal ((history ++ [nodes j]).map e) r
    · dsimp only at hr
      split at hr
      · exact (ih _ _ _ _ hr).trans hmono
      · simp [trace] at hr

private theorem one_step {a b : QueryState} (maxBits : Nat) (answer : List Bool → Bool) {n : Nat}
    (hn : 1 ≤ n) (h : queryStep maxBits answer a = some b) :
    Nonempty (EvalsToInTime (queryStep maxBits answer) a (some b) n) := ⟨⟨⟨1, h⟩, hn⟩⟩

/-- The guarded state machine halts within one extra transition beyond
its query budget, even on a path that attempts a forbidden query. These
are oracle protocol transitions, with computation of a query word kept
inside its transition. -/
theorem guarded_query_clock (maxBits : Nat) (answer : List Bool → Bool)
    (fuel : Nat) (tree : OracleDecision CircuitQuery Bool) :
    Nonempty (EvalsToInTime (queryStep maxBits answer) (.running fuel tree)
      (some (.finished (runGuarded maxBits answer fuel tree))) (fuel + 1)) := by
  induction fuel generalizing tree with
  | zero =>
    cases tree <;> exact one_step maxBits answer (by omega) rfl
  | succ fuel ih =>
    cases tree with
    | result b => exact one_step maxBits answer (by omega) rfl
    | ask q next =>
      by_cases hword : (ActualRankEncoding.encodeCircuit q.2).length ≤ maxBits
      · rw [runGuarded, ite_eq_left hword]
        obtain ⟨hfirst⟩ := one_step maxBits answer (n := 1) le_rfl
          (a := .running (fuel + 1) (.ask q next)) (b := .running fuel (next (typedAnswer answer q)))
          (by simp [queryStep, hword])
        obtain ⟨hrest⟩ := ih (next (typedAnswer answer q))
        exact ⟨EvalsToInTime.trans _ 1 (fuel + 1) _ _ _ hfirst hrest⟩
      · exact one_step maxBits answer (by omega) (by simp [queryStep, runGuarded, hword])

/-- Valid paths reach the same result with the explicit clock and
serialization guard. -/
theorem run_guarded_eq_of_bounds (maxBits : Nat) (answer : List Bool → Bool)
    (fuel : Nat) (tree : OracleDecision CircuitQuery Bool)
    (hcount : (tree.trace (typedAnswer answer)).length ≤ fuel)
    (hword : ∀ q ∈ tree.trace (typedAnswer answer), (ActualRankEncoding.encodeCircuit q.2).length ≤ maxBits) :
    runGuarded maxBits answer fuel tree = .returned (tree.eval (typedAnswer answer)) := by
  induction fuel generalizing tree with
  | zero =>
    cases tree with
    | result _ => rfl
    | ask _ _ => simp [trace] at hcount
  | succ fuel ih =>
    cases tree with
    | result _ => rfl
    | ask q next =>
      rw [runGuarded, ite_eq_left (hword _ (by simp [trace])), eval]
      apply ih
      · simpa [trace] using hcount
      · intro p hp
        exact hword p (by simp [trace, hp])

/-- A locally bounded encoded checker never exhausts either guard, and
its protocol reaches the final result within the specified transition budget. -/
theorem guarded_encoded_checker_runs {h : Nat} (hh : 0 < h) (modulus : Coefficients h)
    [Fact (Irreducible (monicCandidate h modulus))] [DecidableEq (Residue modulus)]
    (e : Coefficients h ≃ Residue modulus) (hmap : ∀ x, e x = quotientValue modulus x)
    (coords : Fin h → Residue modulus →+ ZMod 2) (hspec : ∀ x i, coords i (e x) = x i)
    (cs : List Constraint) (hlocal : ∀ c ∈ cs, c.arity ≤ 3)
    (nodes : Fin (degreeBound cs + 1) → Coefficients h) (answer : List Bool → Bool)
    (history : List (Coefficients h)) (r : Nat) (tape : Fin r → Coefficients h) (claim : Coefficients h) :
    let tree := encodedCheckerDecision modulus cs nodes history tape claim
    let fuel := r * ((degreeBound cs + 1) * h)
    let maxBits := queryWordBound r cs.length h (2 ^ h)
    Nonempty (EvalsToInTime (queryStep maxBits answer) (.running fuel tree)
      (some (.finished (.returned (tree.eval (typedAnswer answer))))) (fuel + 1)) := by
  dsimp only
  have hr := run_guarded_eq_of_bounds (queryWordBound r cs.length h (2 ^ h)) answer _ _
    (encoded_checker_query_count modulus cs nodes (typedAnswer answer) history r tape claim)
    (encoded_checker_word_bound hh modulus e hmap coords hspec cs hlocal nodes (typedAnswer answer) history r tape claim)
  rw [← hr]
  exact guarded_query_clock _ _ _ _

end NPOracle.BinaryResidue
