import Theoretical.Hierarchy.Advice.PolynomialSATBatchDecisionModel
import Theoretical.Machines.SAT.RawSATBatchMachineTrace
import Theoretical.Witness.WitnessProbability

namespace NPOracle.RawSATBatch

open Turing Polynomial BitOracleTime

private def tapeEquiv {p q : Nat} (h : p = q) : (Fin p → Bool) ≃ (Fin q → Bool) :=
  Equiv.arrowCongr (finCongr h) (Equiv.refl Bool)

private theorem beforeInput_equiv {p q : Nat} (h : p = q) (word : List Bool) (tape : Fin p → Bool) :
    beforeInput word tape = beforeInput word (tapeEquiv h tape) := by
  subst q
  rfl

private noncomputable def timedDecision {coins slots : Nat} (sim : TimedSimulator coins slots) :
    PolynomialSATBatchDecision where
  machine := simulatorMachine sim
  coins := C coins
  time := (simulatorTime sim).comp (C 2 * X + C 1 + C coins)
  batch word tape := List.ofFn (sim.simulator.query word (tapeEquiv (eval_C : (C coins).eval word.length = coins) tape))
  output oracle word tape :=
    let t := tapeEquiv (eval_C : (C coins).eval word.length = coins) tape
    sim.simulator.output word t (fun i => oracle (sim.simulator.query word t i))
  runs oracle word tape := by
    let eq : (C coins).eval word.length = coins := eval_C
    let t := tapeEquiv eq tape
    obtain ⟨_, actual, recorded⟩ := timed_simulator_trace sim oracle
    obtain ⟨terminal, run, halt, reads⟩ := actual (beforeInput word t)
    obtain ⟨queryLog, readout⟩ := recorded word t
    have frameEq : beforeInput word tape = beforeInput word t := beforeInput_equiv eq word tape
    have timeEq : ((simulatorTime sim).comp (C 2 * X + C 1 + C coins)).eval word.length =
        (simulatorTime sim).eval (beforeInput word t).length := by
      simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X, before_input_length]
    refine ⟨terminal, ?_, halt, reads.trans readout⟩
    rw [frameEq, timeEq, ← queryLog]
    exact run

/-- A timed raw simulator with error at most one third implements a
polynomial fair-tape decision algorithm with a single SAT-query batch. -/
theorem bpp_with_sat_batch_of_timed {coins slots : Nat} (sim : TimedSimulator coins slots)
    (language : List Bool → Prop) (error : ∀ word,
      3 * eventCount (Fin coins → Bool) (fun tape =>
        sim.simulator.output word tape (fun i => answerBit (sim.simulator.query word tape i)) ≠
          characteristic language word) ≤ Fintype.card (Fin coins → Bool)) :
    BPPWithSATBatch language := by
  refine ⟨timedDecision sim, fun word => ?_⟩
  let e := tapeEquiv (eval_C : (C coins).eval word.length = coins)
  let wrong : (Fin coins → Bool) → Prop := fun tape =>
    sim.simulator.output word tape (fun i => answerBit (sim.simulator.query word tape i)) ≠ characteristic language word
  change 3 * eventCount (Fin ((C coins).eval word.length) → Bool) (fun tape => wrong (e tape)) ≤
    Fintype.card (Fin ((C coins).eval word.length) → Bool)
  have count : eventCount _ (fun tape => wrong (e tape)) = eventCount _ wrong := by
    rw [eventCount_card, eventCount_card, Nat.card_congr (e.subtypeEquivOfSubtype (p := wrong))]
  rw [count, Fintype.card_congr e]
  exact error word

end NPOracle.RawSATBatch
