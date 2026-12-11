import Theoretical.Hierarchy.Advice.RawParityTimedAffineModel
import Theoretical.Hierarchy.Advice.RawParityAffineAdvice
import Theoretical.Machines.SAT.RawSATBatch

namespace NPOracle.RawParityWitnessVerifierTM

open Turing StateTransition BinaryResidue BinaryIrreducible LocalArithmetization BatchAdvice RawSATBatch

attribute [local irreducible] parityCircuit parityGateCircuit

private theorem gate_local_constraints {n : Nat} (C : GateCircuit n) : ∀ c ∈ C.constraints, c.arity ≤ 3 := by
  intro c hc
  rw [GateCircuit.constraints, List.mem_append] at hc
  rcases hc with hgate | hpin
  · obtain ⟨j, he⟩ := List.mem_ofFn.mp hgate
    rw [← he]
    cases C.gate j <;> simp [Gate.constraint, pinConstraint, unaryConstraint, binaryConstraint]
  · rw [List.mem_singleton.mp hpin]
    exact Nat.le_of_lt (by decide : 1 < 3)

attribute [local irreducible] parityConstraints parityTailWidth

theorem parity_coordinate_word_bound {h : Nat} (n : Nat) (modulus : Coefficients h)
    [Fact (Irreducible (monicCandidate h modulus))] [DecidableEq (Residue modulus)] (hh : 0 < h)
    (e : Coefficients h ≃ Residue modulus) (he : ∀ x, e x = quotientValue modulus x)
    (coords : Fin h → Residue modulus →+ ZMod 2) (hspec : ∀ x i, coords i (e x) = x i)
    (point : Fin n → Coefficients h) (i : Fin h) :
    (parityPointQuery n modulus point i).length ≤ parityCoordinateWordBound n h := by
  have localConstraints : ∀ c ∈ parityConstraints n, c.arity ≤ 3 := by
    unfold parityConstraints
    exact gate_local_constraints _
  exact raw_residue_query_length hh (parityTailWidth n) modulus e he (coords i) i (fun x => hspec x i)
    (parityConstraints n) localConstraints (List.ofFn point)

theorem timed_parity_local_error {h coins slots : Nat} (n : Nat) (modulus : Coefficients h)
    [Fact (Irreducible (monicCandidate h modulus))] [DecidableEq (Residue modulus)] (hh : 0 < h)
    (e : Coefficients h ≃ Residue modulus) (he : ∀ x, e x = quotientValue modulus x)
    (coords : Fin h → Residue modulus →+ ZMod 2) (hspec : ∀ x i, coords i (e x) = x i)
    (sim : TimedSimulator coins slots) (errors : Nat)
    (herror : ∀ word, word.length ≤ parityCoordinateWordBound n h →
      eventCount (Fin coins → Bool) (fun tape =>
        sim.simulator.output word tape (fun i => answerBit (sim.simulator.query word tape i)) ≠ wordCircuitParity word) ≤ errors)
    (point : Fin n → Residue modulus) (i : Fin h) :
    let word := parityPointQuery n modulus (fun j => e.symm (point j)) i
    let typed := timedParitySimulator n h sim
    eventCount (Fin coins → Bool) (fun tape =>
      typed.output word tape (fun slot => circuitSATBit (typed.query word tape slot)) ≠ wordCircuitParity word) ≤ errors := by
  let word := parityPointQuery n modulus (fun j => e.symm (point j)) i
  have hlen := parity_coordinate_word_bound n modulus hh e he coords hspec (fun j => e.symm (point j)) i
  have hsame (tape : Fin coins → Bool) := timed_simulator_typed_output sim (parityCoordinateWordBound n h) word tape hlen
  change eventCount (Fin coins → Bool) (fun tape => (timedParitySimulator n h sim).output word tape
    (fun slot => circuitSATBit ((timedParitySimulator n h sim).query word tape slot)) ≠ wordCircuitParity word) ≤ errors
  unfold timedParitySimulator
  simp_rw [hsame]
  exact herror word hlen

/-- With an actual timed SAT-batch simulator, the finite advice theorem
applies directly under the error condition for its raw SAT responses.
The auxiliary SAT width is computed from the simulator's polynomial
query-length bound at the largest needed coordinate-query length. -/
theorem timed_raw_affine_sat_advice {h coins slots : Nat} (n : Nat) (modulus : Coefficients h)
    [Fact (Irreducible (monicCandidate h modulus))] [Fintype (Residue modulus)] [DecidableEq (Residue modulus)]
    (hh : 0 < h) (hslots : 0 < slots) (e : Coefficients h ≃ Residue modulus) (he : ∀ x, e x = quotientValue modulus x)
    (coords : Fin h → Residue modulus →+ ZMod 2) (hspec : ∀ x i, coords i (e x) = x i)
    (nodes : Fin (degreeBound (parityConstraints n) + 1) → Residue modulus)
    (hnodes : Function.Injective nodes) (hnonzero : ∀ j, nodes j ≠ 0)
    (sim : TimedSimulator coins slots) (errors : Nat)
    (herror : ∀ word, word.length ≤ parityCoordinateWordBound n h →
      eventCount (Fin coins → Bool) (fun tape =>
        sim.simulator.output word tape (fun i => answerBit (sim.simulator.query word tape i)) ≠ wordCircuitParity word) ≤ errors)
    (hbudget : 100 * (degreeBound (parityConstraints n) + 1) * (h * errors) ≤ 2 ^ coins) :
    let k := adviceTapeCount n ((degreeBound (parityConstraints n) + 1) * (h * slots))
    let typed := timedParitySimulator n h sim
    let query := fun (_ : Fin (degreeBound (parityConstraints n) + 1)) => pointSATQueries n modulus e typed
    let respond := fun (_ : Fin (degreeBound (parityConstraints n) + 1)) => pointSATResponse n modulus e typed
    let readBit (value : Residue modulus) : Bool := decide (value = 1)
    ∃ (tapes : Fin k → ((Fin n → Residue modulus) × (Fin coins → Bool))) (threshold : Nat), ∀ (x : Transcript n) guess,
      (∃ mask assignments,
        checkSATCertificates (fun j => affineBatchQueries nodes query (fun i => bit (x i)) (tapes j))
          (fun j => affineBatchOut nodes respond readBit (fun i => bit (x i)) (tapes j)) threshold guess mask assignments = true) ↔
      guess = wordCircuitParity (List.ofFn x) :=
  parity_affine_sat_advice_local n modulus hh hslots e he coords hspec nodes hnodes hnonzero
    (timedParitySimulator n h sim) errors (timed_parity_local_error n modulus hh e he coords hspec sim errors herror)
    (by simpa using hbudget)

/-- Each selected typed assignment can also be checked by the actual
machine on the original SAT bytes generated at that point. -/
theorem timed_point_sat_assignment {h coins slots : Nat} (n : Nat) (modulus : Coefficients h)
    [Fact (Irreducible (monicCandidate h modulus))] [DecidableEq (Residue modulus)] (hh : 0 < h)
    (e : Coefficients h ≃ Residue modulus) (he : ∀ x, e x = quotientValue modulus x)
    (coords : Fin h → Residue modulus →+ ZMod 2) (hspec : ∀ x i, coords i (e x) = x i)
    (sim : TimedSimulator coins slots) (point : Fin n → Residue modulus) (tape : Fin coins → Bool) (slot : Fin (h * slots))
    (assignment : Transcript (sim.queryLength.eval (parityCoordinateWordBound n h)))
    (hyes : (pointSATQueries n modulus e (timedParitySimulator n h sim) point tape slot).eval assignment = true) :
    let raw := pointRawSATQueries n modulus e sim point tape slot
    ∃ finish : SATWitnessVerificationTM.Cfg,
      Nonempty (EvalsToInTime SATWitnessVerificationTM.machine.step
        (SATWitnessVerificationTM.start raw (witnessWord raw assignment)) (some finish)
        (SATWitnessVerificationTM.timeBound raw.length)) ∧ finish.l = none ∧ finish.stk (.evaluate .results) = [true] := by
  let pair : Fin h × Fin slots := finProdFinEquiv.symm slot
  let raw := pointRawSATQueries n modulus e sim point tape slot
  have hlen : raw.length ≤ sim.queryLength.eval (parityCoordinateWordBound n h) := by
    change (sim.simulator.query (parityPointQuery n modulus (fun j => e.symm (point j)) pair.1) tape pair.2).length ≤ _
    apply (sim.queriesBounded _ tape pair.2).trans
    apply nat_polynomial_eval_monotone
    exact parity_coordinate_word_bound n modulus hh e he coords hspec _ pair.1
  exact typed_yes_runs_raw_verifier raw hlen assignment hyes

end NPOracle.RawParityWitnessVerifierTM
