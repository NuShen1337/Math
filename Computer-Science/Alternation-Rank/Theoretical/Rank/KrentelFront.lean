import Theoretical.Rank.KrentelThreshold
import Theoretical.Rank.KrentelCount

namespace NPOracle.Krentel

open BitEmit BitOracleTime BitOracleReplay ProjectionBucket RankTruncation
  TodaExistential.Timed SATQueryCertificate BitQuerySubstitution

private theorem interval_count {n : Nat} (P : Fin n → Prop) (v : Fin n)
    (iff : ∀ i, P i ↔ i.val < v.val) : eventCount _ P = v.val := by
  classical
  have eq : Finset.univ.filter P = Finset.Iio v := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,iff,Finset.mem_Iio]
    rfl
  unfold eventCount
  rw [eq,Fin.card_Iio]

/-- The integer encoded by the genuine answers is recovered from the
number of true strict threshold tests. The zero transcript gives an
empty initial interval and needs no exceptional query. -/
theorem front (M : Machine) {L : List Bool → Prop} (np : InNP L)
    (time : Polynomial Nat) (b : List Bool → Nat) (hb : Counts id b)
    (hk : Counts id (fun w => 2^b w))
    (f : List Bool → List Bool) (qs : List Bool → List (List Bool))
    (log : ∀ w, TracedReturns M (characteristic L) w (f w) (time.eval w.length) (qs w))
    (budget : ∀ w, (qs w).length ≤ b w) :
    ∃ G : Generator, ∀ w, BitOracleCount.decode (EmptyRaw.exactBits (G.generate w)) =
      2 * binaryValue (padded M w (b w) (run (guarded M L w (time.eval w.length)))) := by
  obtain ⟨K,hK,test⟩ := guarded_threshold M time np hb
  let u := fun w (i : Fin (2^b w)) => ThresholdEncoding.unary i.val ++ w
  obtain ⟨G,count⟩ := count_queries hK hk u (Writes.input _)
  refine ⟨G,fun w => ?_⟩
  rw [count]
  obtain ⟨c,trace,halt,_⟩ := log w
  let v := run (guarded M L w (time.eval w.length))
  let a := padded M w (b w) v
  refine congrArg (2 * ·) (interval_count (fun i => K (u w i))
    ⟨binaryValue a,binary_bound a⟩ (fun i => (test w i).trans ?_))
  constructor
  · rintro ⟨x,cert,lt⟩
    exact lt.trans_le (padded_max M L w trace halt (budget w) cert).1
  · exact fun lt => ⟨v,runs_certified (run_spec _),lt⟩

end NPOracle.Krentel
