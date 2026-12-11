import Theoretical.Hierarchy.Advice.RawParityConstructedAffineModel
import Theoretical.Hierarchy.Advice.RawParityAffine
import Theoretical.Hierarchy.Advice.RawParityTimedAffine
import Theoretical.Hierarchy.Field.ConstructedResidueChecker
import Theoretical.Hierarchy.Field.CoordinateCheckerResources

namespace NPOracle.RawParityWitnessVerifierTM

open BinaryResidue BinaryIrreducible LocalArithmetization LocalArithmetization.CoordinateCircuit BinarySumCheckField OracleDecision

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth

theorem selected_parity_field (n : Nat) :
    ∃ modulus : Coefficients (selectedParityFieldWidth n), selectedParityModulus n = some modulus ∧
      Irreducible (monicCandidate (selectedParityFieldWidth n) modulus) ∧ Function.Injective (selectedParityNodes n) ∧
      ∀ j, quotientValue modulus (selectedParityNodes n j) ≠ 0 :=
  checker_modulus_and_nodes n (degreeBound (parityConstraints n))

theorem selected_parity_card_bound (n : Nat) :
    2 ^ selectedParityFieldWidth n ≤ 2 * target n (degreeBound (parityConstraints n)) :=
  width_pow_bound n (degreeBound (parityConstraints n))

private theorem singleton_flatMap {A B : Type} (f : A → B) (xs : List A) :
    xs.flatMap (fun x => [f x]) = xs.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.singleton_append, List.map_cons, ih]

private theorem affine_tree_trace {Q : Type} {slots : Nat} (query : Fin slots → Q)
    (output : (Fin slots → Bool) → Bool) (candidate : Q → Bool) :
    (affineDecisionTree query output).trace candidate = List.ofFn query := by
  simp only [affineDecisionTree, trace_and_then, trace, List.append_nil, trace_collect, List.ofFn_eq_map, singleton_flatMap]

private theorem affine_tree_eval {Q : Type} {slots : Nat} (query : Fin slots → Q)
    (output : (Fin slots → Bool) → Bool) (answer : Q → Bool) :
    (affineDecisionTree query output).eval answer = output (fun i => answer (query i)) := by
  simp only [affineDecisionTree, eval_and_then, eval_collect, eval]

/-- The searched field, fixed interpolation nodes, and actual query
spellings form a single fixed batch, independent of candidate replies. -/
theorem constructed_affine_batch (word : List Bool) (direction : Fin word.length → Coefficients (selectedParityFieldWidth word.length)) :
    ∃ modulus, selectedParityModulus word.length = some modulus ∧
      ∀ candidate, (constructedAffineDecision word direction).map (fun tree => tree.trace candidate) =
        some (List.ofFn (parityAffineQueries word.length modulus (selectedParityNodes word.length) word.get direction)) := by
  obtain ⟨modulus, hm, _, _, _⟩ := selected_parity_field word.length
  refine ⟨modulus, hm, ?_⟩
  intro candidate
  simp only [constructedAffineDecision, hm, bind, Option.bind_some, Option.pure_def, Option.map_some, affine_tree_trace]

/-- Evaluating the constructed checker on the raw parity language returns
the correct bit on every direction; field selection cannot fail. -/
theorem constructed_affine_exact (word : List Bool) (direction : Fin word.length → Coefficients (selectedParityFieldWidth word.length)) :
    (constructedAffineDecision word direction).map (fun tree => tree.eval wordCircuitParity) = some (wordCircuitParity word) := by
  obtain ⟨modulus, hm, hirr, hnodes, _⟩ := selected_parity_field word.length
  let : Fact (Irreducible (monicCandidate (selectedParityFieldWidth word.length) modulus)) := ⟨hirr⟩
  let : DecidableEq (Residue modulus) := Classical.decEq _
  obtain ⟨e, coords, he, hspec⟩ := quotient_coordinates_exist modulus
  have hh : 0 < selectedParityFieldWidth word.length := width_pos _ _
  have exactBit := parity_affine_exact modulus hh e he coords hspec word (selectedParityNodes word.length)
    hnodes direction
  simp only [constructedAffineDecision, hm, bind, Option.bind_some, Option.pure_def, Option.map_some,
    affine_tree_eval, exactBit]

end NPOracle.RawParityWitnessVerifierTM
