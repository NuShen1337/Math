import Theoretical.Rank.KrentelFront
import Theoretical.Rank.KrentelBudget
import Theoretical.Rank.KrentelPositive

namespace NPOracle.Krentel

open BitEmit BitOracleTime BitOracleReplay ProjectionBucket RankTruncation
  TodaExistential.Timed SATQueryCertificate BitQuerySubstitution

/-- There is only one call to the exact-value function. Its decoded
answer is twice the padded reply value, never an encoding of the
possibly much longer output of the original machine. -/
theorem hard {f : List Bool → List Bool} (h : InFPLogNP f) :
    MetricReduction f EmptyRaw.exactBits := by
  obtain ⟨L,np,M,time,p,works⟩ := h
  choose qs log budget using works
  obtain ⟨G,eq⟩ := front M np time (width p) (width_clock p) (slots_clock p) f qs log budget
  obtain ⟨H,post⟩ := post_writer M L time p f qs log budget
    (fun w => EmptyRaw.exactBits (G.generate w)) eq
  exact ⟨G,H,fun w => (post w).symm⟩

theorem empty_complete : Complete EmptyRaw.exactBits :=
  ⟨EmptyRaw.exactBits_mem,fun _ hf => hard hf⟩

theorem positive_complete
    (G : (w : List Bool) → SignedDAG (NegativeRaw.D0.width w))
    (signs : ∀ w i j, ¬(G w).neg i j) :
    ∃ f, Complete f ∧ ∀ w out, f w = out ↔ out.length = EmptyRaw.rounds w ∧
      IsRank (G w) (NegativeRaw.D0.eval w) (topSystem _) (ThresholdEncoding.readNat out) :=
  ⟨EmptyRaw.exactBits,empty_complete,fun w out =>
    eq_comm.trans (positive_value w out (G w) (signs w))⟩

end NPOracle.Krentel
