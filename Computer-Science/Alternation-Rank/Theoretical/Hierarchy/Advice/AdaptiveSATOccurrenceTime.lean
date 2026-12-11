import Theoretical.Hierarchy.Advice.AdaptiveSATOccurrenceTimeModel
import Theoretical.Machines.SAT.SATWitnessOccurrenceTM
import Theoretical.Hierarchy.Advice.AdaptiveSATBlocks

namespace NPOracle.AdaptiveSATBlocks

open Turing StateTransition SATQueryCertificate Polynomial

noncomputable section

theorem eval_occurrenceTime (G : Generator) (coins calls : Polynomial Nat) (length : Nat) :
    (occurrenceTime G coins calls).eval length =
      SATWitnessOccurrenceTM.timeBound G length (coins.eval length) (calls.eval length)
        (uniformLayout G coins calls length).witness := by
  simp only [occurrenceTime, SATWitnessOccurrenceTM.timeBound, SATNestedFrameTM.timeBound, GeneratedSATWitnessCall.timeBound,
    GeneratedSATWitnessCall.workBound, uniformLayout, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp,
    Polynomial.eval_C, Polynomial.eval_X]
  omega

theorem time_mono_history (G : Generator) (word tape witness : Nat) {h cap : Nat} (bound : h ≤ cap) :
    SATWitnessOccurrenceTM.timeBound G word tape h witness ≤ SATWitnessOccurrenceTM.timeBound G word tape cap witness := by
  have lengths : 4 * word + 2 * tape + h + 3 ≤ 4 * word + 2 * tape + cap + 3 := by omega
  have clocks := RawSATBatch.nat_polynomial_eval_monotone (GeneratedSATWitnessTM.clock G) lengths
  unfold SATWitnessOccurrenceTM.timeBound SATNestedFrameTM.timeBound GeneratedSATWitnessCall.timeBound
    GeneratedSATWitnessCall.workBound
  gcongr

/-- Check a claimed SAT witness directly from the original word, the
chosen repetition's bit tape, and its raw answer prefix. The same
polynomial in original input length applies to every occurrence. -/
theorem run_uniform_occurrence (G : Generator) (coins calls : Polynomial Nat) (input : List Bool) :
    let s := uniformLayout G coins calls input.length
    ∀ (tapes : Tapes s) (i : Fin s.slots) (past : History i) (a : Transcript s.witness),
      let p := finProdFinEquiv.symm i
      let random := tapeWord (tapes p.1)
      let pastWord := List.ofFn (repeatedHistory i past)
      Nonempty (EvalsToInTime (SATWitnessOccurrenceTM.machine G).step
        (SATWitnessOccurrenceTM.start G input random pastWord (List.ofFn a))
        (some (SATWitnessOccurrenceTM.final G (verify s (uniformQuery G coins calls input) tapes i past a)))
        ((occurrenceTime G coins calls).eval input.length)) := by
  dsimp only
  intro tapes i past a
  let s := uniformLayout G coins calls input.length
  let p : Fin s.copies × Fin s.calls := finProdFinEquiv.symm i
  let random := tapeWord (tapes p.1)
  let pastWord := List.ofFn (repeatedHistory i past)
  have fits : (G.query (frame input random) pastWord).length ≤ s.witness :=
    uniform_query_bound G coins calls input (tapes p.1) p.2 (repeatedHistory i past)
  obtain ⟨run⟩ := SATWitnessOccurrenceTM.run_occurrence G input random pastWord fits a
  have coinsSize : random.length = s.coins := List.length_ofFn
  have prefixSize : pastWord.length ≤ s.calls := by
    change (List.ofFn (repeatedHistory i past)).length ≤ s.calls
    simpa only [List.length_ofFn] using p.2.isLt.le
  have cost := time_mono_history G input.length random.length s.witness prefixSize
  have clock : (occurrenceTime G coins calls).eval input.length =
      SATWitnessOccurrenceTM.timeBound G input.length s.coins s.calls s.witness :=
    eval_occurrenceTime G coins calls input.length
  rw [← coinsSize] at clock
  exact ⟨⟨run.toEvalsTo, run.steps_le_m.trans (cost.trans_eq clock.symm)⟩⟩

end

end NPOracle.AdaptiveSATBlocks
