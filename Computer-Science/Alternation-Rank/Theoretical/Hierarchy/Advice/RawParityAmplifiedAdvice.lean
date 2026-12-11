import Theoretical.Hierarchy.Advice.RawParityAmplifiedAdviceModel
import Theoretical.Hierarchy.Advice.RawParityTimedAffine
import Theoretical.Machines.SAT.RawSATBatchRepeat

namespace NPOracle.RawParityWitnessVerifierTM

open BinaryResidue BinaryIrreducible LocalArithmetization BatchAdvice RawSATBatch

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth

private theorem amplified_typed_error {coins slots : Nat} (n h : Nat) (hh : 0 < h) (sim : TimedSimulator coins slots)
    (word : List Bool) (hword : word.length ≤ parityCoordinateWordBound n h)
    (herr : 3 * eventCount (Fin coins → Bool) (fun tape =>
      sim.simulator.output word tape (fun i => answerBit (sim.simulator.query word tape i)) ≠ wordCircuitParity word) ≤ 2 ^ coins) :
    let typed := amplifiedParitySimulator n h sim
    eventCount (ParityRepeatTape n h coins) (fun tapes =>
      typed.output word tapes (fun i => circuitSATBit (typed.query word tapes i)) ≠ wordCircuitParity word) ≤
      Fintype.card (ParityRepeatTape n h coins) / parityErrorDenominator n h := by
  dsimp only
  let budget := parityErrorDenominator n h
  let k := amplificationCopies budget
  let repeated := sim.simulator.repeat k
  have hfit (tapes : ParityRepeatTape n h coins) (slot : Fin (parityRepeats n h * slots)) :
      (repeated.query word tapes slot).length ≤ sim.queryLength.eval (parityCoordinateWordBound n h) := by
    let pair : Fin (parityRepeats n h) × Fin slots := finProdFinEquiv.symm slot
    exact (sim.queriesBounded word (tapes pair.1) pair.2).trans (nat_polynomial_eval_monotone _ hword)
  have hagree (tapes : ParityRepeatTape n h coins) :=
    typed_batch_output repeated (sim.queryLength.eval (parityCoordinateWordBound n h)) word tapes (hfit tapes)
  change eventCount (ParityRepeatTape n h coins)
    (fun tapes => (repeated.typed (sim.queryLength.eval (parityCoordinateWordBound n h))).output word tapes
      (fun i => circuitSATBit ((repeated.typed (sim.queryLength.eval (parityCoordinateWordBound n h))).query word tapes i)) ≠
        wordCircuitParity word) ≤ _
  simp_rw [hagree]
  have hb : 0 < budget := by
    dsimp only [budget, parityErrorDenominator]
    positivity
  exact repeat_output_budget sim.simulator word (wordCircuitParity word) budget hb answerBit (by simpa using herr)

/-- One-third error for the original uniform SAT batch suffices. Repeat
independent blocks in parallel, then use one common tape and threshold
advice with executable SAT-assignment certificates for both answers. -/
theorem amplified_timed_raw_affine_sat_advice {h coins slots : Nat} (n : Nat) (modulus : Coefficients h)
    [Fact (Irreducible (monicCandidate h modulus))] [Fintype (Residue modulus)] [DecidableEq (Residue modulus)]
    (hh : 0 < h) (hslots : 0 < slots) (e : Coefficients h ≃ Residue modulus) (he : ∀ x, e x = quotientValue modulus x)
    (coords : Fin h → Residue modulus →+ ZMod 2) (hspec : ∀ x i, coords i (e x) = x i)
    (nodes : Fin (degreeBound (parityConstraints n) + 1) → Residue modulus)
    (hnodes : Function.Injective nodes) (hnonzero : ∀ j, nodes j ≠ 0)
    (sim : TimedSimulator coins slots)
    (herror : ∀ word, word.length ≤ parityCoordinateWordBound n h →
      3 * eventCount (Fin coins → Bool) (fun tape =>
        sim.simulator.output word tape (fun i => answerBit (sim.simulator.query word tape i)) ≠ wordCircuitParity word) ≤ 2 ^ coins) :
    let typed := amplifiedParitySimulator n h sim
    let query := fun (_ : Fin (degreeBound (parityConstraints n) + 1)) => pointSATQueries n modulus e typed
    let respond := fun (_ : Fin (degreeBound (parityConstraints n) + 1)) => pointSATResponse n modulus e typed
    let readBit (value : Residue modulus) : Bool := decide (value = 1)
    let k := adviceTapeCount n ((degreeBound (parityConstraints n) + 1) * (h * (parityRepeats n h * slots)))
    ∃ (tapes : Fin k → ((Fin n → Residue modulus) × ParityRepeatTape n h coins)) (threshold : Nat), ∀ (x : Transcript n) guess,
      (∃ mask assignments,
        checkSATCertificates (fun j => affineBatchQueries nodes query (fun i => bit (x i)) (tapes j))
          (fun j => affineBatchOut nodes respond readBit (fun i => bit (x i)) (tapes j)) threshold guess mask assignments = true) ↔
      guess = wordCircuitParity (List.ofFn x) := by
  let budget := parityErrorDenominator n h
  let errors := Fintype.card (ParityRepeatTape n h coins) / budget
  have hpositive : 0 < parityRepeats n h * slots := by
    dsimp only [parityRepeats, amplificationCopies, parityErrorDenominator]
    positivity
  refine parity_affine_sat_advice_local n modulus hh hpositive e he coords hspec nodes hnodes hnonzero
    (amplifiedParitySimulator n h sim) errors ?_ ?_
  · intro point i
    let word := parityPointQuery n modulus (fun j => e.symm (point j)) i
    have hlen : word.length ≤ parityCoordinateWordBound n h :=
      parity_coordinate_word_bound n modulus hh e he coords hspec _ i
    exact amplified_typed_error n h hh sim word hlen (herror word hlen)
  · have hm : 100 * (degreeBound (parityConstraints n) + 1) * (h * errors) = errors * budget := by
      unfold budget parityErrorDenominator
      ac_rfl
    rw [hm]
    exact Nat.div_mul_le_self _ _

end NPOracle.RawParityWitnessVerifierTM
