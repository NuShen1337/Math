import Theoretical.Hierarchy.Advice.UniformParityCheckModel
import Theoretical.Hierarchy.Field.ResidueRoundBatch
import Theoretical.Hierarchy.Advice.RawParityFixedTopology
import Theoretical.Hierarchy.Advice.RawParityCircuitChecker
import Theoretical.Hierarchy.Field.ConstructedResidueChecker

namespace NPOracle.RawParityWitnessVerifierTM.UniformCheck

open BinaryResidue LocalArithmetization BinarySumCheckField
  BitEmit SATQueryCertificate

open BinaryIrreducible

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth

theorem field (n : Nat) :
    checkerModulus (parityTailWidth n) (degree n) = some (modulus n) ∧
    Irreducible (monicCandidate (bits n) (modulus n)) := by
  obtain ⟨m,h,irr,_⟩ := checker_modulus_and_nodes (parityTailWidth n) (degree n)
  rw [modulus,h]
  exact ⟨rfl,irr⟩

private theorem reply_eq (w : List Bool) (candidate : List Bool → Bool)
    (tape : Transcript (coins w.length)) (i : Fin (parityTailWidth w.length))
    (j : Fin (degree w.length+1)) (k : Fin (bits w.length)) :
    candidate (query w tape (finProdFinEquiv (finProdFinEquiv (i,j),k))) =
    candidate (Rounds.question (modulus w.length) (parityConstraints w.length) (nodes w.length)
      (history w) (tapeEquiv w.length tape) i j k) := by
  simp only [query,Equiv.symm_apply_apply]

theorem as_checker (w : List Bool) (candidate : List Bool → Bool)
    (tape : Transcript (coins w.length)) :
    runConstructedChecker (parityConstraints w.length) (parityTailWidth w.length)
      (wordParityOracle candidate) (history w) (tapeEquiv w.length tape)
      (encodedBit (bits w.length) (candidate w)) = some (run w candidate tape) := by
  have hm := (field w.length).1
  unfold degree at hm
  rw [runConstructedChecker,hm]
  unfold run post
  have h := Rounds.eval_batch (modulus w.length) (parityConstraints w.length)
    (nodes w.length) (history w) (tapeEquiv w.length tape)
    (encodedBit (bits w.length) (candidate w)) candidate
  refine (congrArg some h.symm).trans ?_
  apply congrArg some
  apply congrArg (fun samples => Rounds.verify (modulus w.length) (parityConstraints w.length)
    (nodes w.length) (history w) (tapeEquiv w.length tape) samples
    (encodedBit (bits w.length) (candidate w)))
  apply congrArg Rounds.answer
  funext i j k
  exact (reply_eq w candidate tape i j k).symm

private theorem bit_eq (n : Nat) (b : Bool) :
    quotientValue (modulus n) (encodedBit (bits n) b) = bit b := by
  have h : 0 < bits n := width_pos _ _
  cases b
  · exact quotient_zero _
  · exact quotient_one h _

private theorem claim_iff (w : List Bool) (b : Bool)
    [Fact (Irreducible (monicCandidate _ (modulus w.length)))] :
    quotientValue (modulus w.length) (encodedBit (bits w.length) b) =
      SumCheck.partialSum (traceValue (parityConstraints w.length))
        ((history w).map (quotientValue (modulus w.length))) (parityTailWidth w.length) ↔
    b = wordCircuitParity w := by
  let : CharP (Residue (modulus w.length)) 2 :=
    ((AdjoinRoot.of (monicCandidate _ (modulus w.length))).charP_iff_charP 2).mp inferInstance
  have target := fixed_topology_parity_extension (F := Residue (modulus w.length)) w
  rw [List.ofFn_get] at target
  rw [← parityConstraints, ← parityTailWidth] at target
  change SumCheck.partialSum (traceValue (parityConstraints w.length))
    (w.map (bit (R := Residue (modulus w.length)))) (parityTailWidth w.length) = _ at target
  simp only [history,List.map_map,Function.comp_def,bit_eq,target]
  cases b <;> cases wordCircuitParity w <;> simp [bit]

theorem complete (w : List Bool) (candidate : List Bool → Bool)
    (honest : ∀ q, candidate q = wordCircuitParity q) (tape : Transcript (coins w.length)) :
    run w candidate tape = true := by
  let : Fact (Irreducible (monicCandidate _ (modulus w.length))) := ⟨(field w.length).2⟩
  have typed (n : Nat) (C : BooleanCircuit n) : wordParityOracle candidate n C = circuitParity C := by
    rw [wordParityOracle,honest,wordCircuitParity,read_parity_circuit_encode]
  apply Option.some.inj
  rw [← as_checker]
  exact run_constructed_checker_complete _ _ _ typed (modulus w.length) (field w.length).1 _ _ _
    ((claim_iff w _).mpr (honest w))

theorem sound (w : List Bool) (candidate : List Bool → Bool)
    (wrong : candidate w ≠ wordCircuitParity w) :
    (∑ t : Transcript (coins w.length), uniformPrior _ t *
      ((indicator (run w candidate t = true) 1 : Nat) : ℝ)) ≤ 1 / 4 := by
  let : Fact (Irreducible (monicCandidate _ (modulus w.length))) := ⟨(field w.length).2⟩
  have bad := mt (claim_iff w (candidate w)).mp wrong
  have h := run_constructed_checker_sound (parityConstraints w.length) (parityTailWidth w.length)
    (wordParityOracle candidate) (modulus w.length) (field w.length).1 (history w) _ bad
  have card := Fintype.card_congr (tapeEquiv w.length)
  rw [← Equiv.sum_comp (tapeEquiv w.length)] at h
  simp only [uniformPrior,← card,as_checker,Option.some.injEq] at h ⊢
  exact h

end NPOracle.RawParityWitnessVerifierTM.UniformCheck
