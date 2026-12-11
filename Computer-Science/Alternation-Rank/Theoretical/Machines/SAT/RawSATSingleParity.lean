import Theoretical.Machines.SAT.RawSATSingleParityModel
import Theoretical.Machines.SAT.RawSATIsolation
import Theoretical.Hierarchy.Advice.ParityBatchOneQueryResources

namespace NPOracle.ParityIsolation

open BinaryResidue ParityBatchOneQuery

theorem raw_isolation_single_exact (word : List Bool) (tape : Coin word.length → Bool) :
    wordCircuitParity (rawIsolationSingle word tape) = rawIsolationAnswer word tape wordCircuitParity := by
  rw [rawIsolationSingle, compress_words_exact, List.ofFn_get]
  rfl

theorem raw_isolation_single_size (word : List Bool) (tape : Coin word.length → Bool) :
    (rawIsolationSingle word tape).length ≤ singleQuerySizeBound word.length := by
  obtain ⟨count, resource⟩ := raw_sat_to_parity_resources word tape
  let words := rawIsolationBatch word tape
  let limit := querySizeBound ((word.length + 7) ^ 2)
  have hwords (i : Fin words.length) : (words.get i).length ≤ limit := resource _ (List.get_mem _ _)
  simpa only [rawIsolationSingle, singleQuerySizeBound, ← count, words, limit] using compress_words_length words.get limit hwords

/-- Randomized many-one reduction from the actual SAT word language to one
word of the actual parity language. Invalid inputs remain NO on all tapes. -/
theorem randomized_raw_sat_to_single_parity (word : List Bool) :
    (CircuitSATGeneratorTM.SAT word →
      3 * eventCount (Coin word.length → Bool) (fun tape => wordCircuitParity (rawIsolationSingle word tape) = false) ≤
        2 ^ Fintype.card (Coin word.length)) ∧
    (¬CircuitSATGeneratorTM.SAT word → ∀ tape : Coin word.length → Bool, wordCircuitParity (rawIsolationSingle word tape) = false) := by
  simp_rw [raw_isolation_single_exact]
  exact randomized_raw_sat_to_parity word

end NPOracle.ParityIsolation
