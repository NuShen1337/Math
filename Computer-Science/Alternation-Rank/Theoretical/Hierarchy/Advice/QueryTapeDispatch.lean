import Theoretical.Hierarchy.Advice.QueryTapeDispatchModel
import Theoretical.Machines.Core.StackCopyTM
import Theoretical.Machines.Core.TimedMachine
import Theoretical.Hierarchy.Field.BinaryResidueClock

namespace NPOracle.QueryTapeDispatch

open StateTransition Turing

/-- Copy a supplied word to the oracle tape with actual TM₂ transitions
and receive its answer in one more oracle transition. The bound covers
the entire transport stage after the word is available. -/
theorem dispatch_word_clock (answer : List Bool → Bool) (word : List Bool) :
    Nonempty (EvalsToInTime (step answer) (start word) (some (.answered (answer word))) (2 * (word.length + 1) + 1)) := by
  obtain ⟨hcopy⟩ := map_timed_run (g := step answer) (image := State.copying)
    (step := fun _ _ h => by rw [step, h]) (StackCopyTM.run_copy word [])
  have hlast : step answer (.copying (StackCopyTM.final word [])) = some (.answered (answer word)) := by
    simp [step, FinTM2.step, TM2.step, StackCopyTM.final, StackCopyTM.config]
  have hlastTime : EvalsToInTime (step answer) (.copying (StackCopyTM.final word []))
      (some (.answered (answer word))) 1 := ⟨⟨1, hlast⟩, le_rfl⟩
  have hr := EvalsToInTime.trans (step answer) (2 * (word.length + 1)) 1 _ _ _ hcopy hlastTime
  simpa [start, Nat.add_comm] using (⟨hr⟩ : Nonempty _)

end NPOracle.QueryTapeDispatch

namespace NPOracle.BinaryResidue

open StateTransition LocalArithmetization LocalArithmetization.CoordinateCircuit BinaryIrreducible

/-- Every concrete query of an encoded checker can be copied to the
oracle tape and answered within the indicated TM₂ transport budget. -/
theorem encoded_checker_query_transport {h : Nat} (hh : 0 < h) (modulus : Coefficients h)
    [Fact (Irreducible (monicCandidate h modulus))] [DecidableEq (Residue modulus)]
    (e : Coefficients h ≃ Residue modulus) (hmap : ∀ x, e x = quotientValue modulus x)
    (coords : Fin h → Residue modulus →+ ZMod 2) (hspec : ∀ x i, coords i (e x) = x i)
    (cs : List Constraint) (hlocal : ∀ c ∈ cs, c.arity ≤ 3)
    (nodes : Fin (degreeBound cs + 1) → Coefficients h) (answer : List Bool → Bool)
    (history : List (Coefficients h)) (r : Nat) (tape : Fin r → Coefficients h) (claim : Coefficients h) :
    ∀ q ∈ (encodedCheckerDecision modulus cs nodes history tape claim).trace (typedAnswer answer),
      let word := ActualRankEncoding.encodeCircuit q.2
      Nonempty (EvalsToInTime (QueryTapeDispatch.step answer) (QueryTapeDispatch.start word)
        (some (.answered (typedAnswer answer q))) (2 * (queryWordBound r cs.length h (2 ^ h) + 1) + 1)) := by
  intro q hq
  have hw := encoded_checker_word_bound hh modulus e hmap coords hspec cs hlocal nodes
    (typedAnswer answer) history r tape claim q hq
  obtain ⟨run⟩ := QueryTapeDispatch.dispatch_word_clock answer (ActualRankEncoding.encodeCircuit q.2)
  exact ⟨⟨run.toEvalsTo, run.steps_le_m.trans (by omega)⟩⟩

end NPOracle.BinaryResidue
