import Paper.SignedUnary
import Paper.EmptyRawHard
import Theoretical.Hierarchy.Advice.BatchReplayProbe

namespace NPOracle.SignedUnary

open NegativeRaw BitEmit TodaExistential.Timed SATQueryCertificate ThresholdEncoding

theorem complete : InNP language ∧ ∀ L, InNP L →
    ∃ R : Generator, ∀ w, language (R.generate w) ↔ L w := by
  refine ⟨language_np,fun L np => ?_⟩
  obtain ⟨G,hG⟩ := EmptyRaw.instance_hard np
  have src : Writes id G.generate := ⟨G,fun _ => rfl⟩
  have q := uniform0.width.pull G.generate src
  have cells := q.mul q
  have bits := BitOracleReplay.Batch.false_writer (cells.add cells)
  obtain ⟨R,hR⟩ := (src.pair bits).pair (Writes.fixed _ (unary 1))
  refine ⟨R,fun w => ?_⟩
  have eq := hR w
  simp only [id_eq] at eq
  rw [eq,frame_iff,← (hG w).2]
  simp only [List.length_replicate,true_and]
  exact ⟨EmptyRaw.one_transfer _ _ _,EmptyRaw.one_transfer _ _ _⟩

end NPOracle.SignedUnary
