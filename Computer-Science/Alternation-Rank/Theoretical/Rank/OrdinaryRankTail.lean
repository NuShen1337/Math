import Theoretical.Rank.RankTailLower
import Theoretical.Machines.BitOracle.NPProgramBatch

namespace NPOracle.RankTruncation.OracleMachine

open BitOracleTime TodaExistential.Timed

theorem frequent {c : Polynomial Nat} (M : Inputs c.eval) (O L : List Bool → Prop)
    (np : InNP O) (clock : Clock M) (valid : RespectsGraph M O)
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => (M w t).answer O ≠ characteristic L w) ≤ Fintype.card (Transcript (c.eval w.length)))
    (hard : ¬InBPPNPBatch L) (p : Polynomial Nat) (cut : Nat) :
    ∃ w : List Bool, cut ≤ w.length ∧ Fintype.card (Transcript (c.eval w.length)) <
      6 * eventCount (Transcript (c.eval w.length)) (fun t => (M w t).reaches O (p.eval w.length+1)) := by
  obtain ⟨D,U,V,out,r⟩ := realization c M np clock valid
  obtain ⟨w,hw,bad⟩ := frequent_overflow D L U V
    (by simpa only [out] using err) hard p cut
  have same : overflow D p.eval w = fun t => (M w t).reaches O (p.eval w.length+1) :=
    funext fun t => congrFun (r w t) _
  exact ⟨w,hw,by rw [← same]; exact bad⟩

theorem large_graph {c : Polynomial Nat} (M : Inputs c.eval) (O L : List Bool → Prop)
    (np : InNP O) (clock : Clock M) (valid : RespectsGraph M O)
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => (M w t).answer O ≠ characteristic L w) ≤ Fintype.card (Transcript (c.eval w.length)))
    (hard : ¬InBPPNPBatch L) (p : Polynomial Nat) (cut : Nat) :
    ∃ w : List Bool, cut ≤ w.length ∧ ∃ t,
      let B := M w t
      RankAtLeast B.graph B.output (topSystem B.q) (p.eval w.length+1) := by
  obtain ⟨w,hw,bad⟩ := frequent M O L np clock valid err hard p cut
  refine ⟨w,hw,?_⟩
  by_contra none
  have empty : (fun t => (M w t).reaches O (p.eval w.length+1)) = fun _ => False := by
    funext t
    apply propext
    exact iff_false_intro fun h => none ⟨t,rank_monotone (fun _ _ _ => trivial) h⟩
  rw [empty] at bad
  simp [eventCount] at bad

end NPOracle.RankTruncation.OracleMachine
