import Theoretical.Rank.RankBatchClock
import Theoretical.Rank.RankProgramNP
import Theoretical.Rank.RankTruncation
import Theoretical.Rank.RankTruncationError
import Theoretical.Rank.RankTruncationBoost

namespace NPOracle.RankTruncation

open BatchAdvice BitOracleTime TodaExistential.Timed Polynomial RawSATBatch

def splitCoin (n : Nat) : Transcript (n+1) ≃ Transcript n × Bool :=
  (Fin.snocEquiv (fun _ : Fin (n+1) => Bool)).symm.trans (Equiv.prodComm _ _)

theorem tail_batch (c p : Polynomial Nat) (D : Family c.eval) (L : List Bool → Prop)
    (clock : Clocked D) (valid : Valid D)
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => actual D w t ≠ characteristic L w) ≤ Fintype.card (Transcript (c.eval w.length)))
    (tail : ∀ w : List Bool, 6 * eventCount (Transcript (c.eval w.length))
      (overflow D p.eval w) ≤ Fintype.card (Transcript (c.eval w.length))) :
    InBPPNPBatch L := by
  obtain ⟨A,_,spec⟩ := install c p D clock
  obtain ⟨O,np,oracle⟩ := Uniform.batch clock (p := fun a => p.eval a.1.length)
    (fun a => valid a.1 a.2)
  apply boost A O L np
  intro w
  obtain ⟨e,he⟩ := spec w
  let f := e.trans (splitCoin (c.eval w.length))
  let bad := fun z => fallback (actual D w) (overflow D p.eval w) z ≠ characteristic L w
  have eq : ∀ t, A.output (characteristic O) w t =
      fallback (actual D w) (overflow D p.eval w) (f t) := by
    intro t
    rw [(he t).2]
    let s := sampleTape (e t)
    let d := D w s
    let reply : Transcript (p.eval w.length+1) :=
      fun i => characteristic O (query (c := c.eval) w s i.val)
    have correct : ∀ i, reply i = true ↔ d.reaches (i.val+1) := by
      classical
      intro i
      unfold reply characteristic
      rw [decide_eq_true_eq]
      exact oracle ⟨w,s⟩ i
    obtain ⟨r,hr⟩ := rank_exists d.graph d.output d.system (valid w s)
    obtain ⟨lastBit,out⟩ := readout (valid w s) hr reply correct (e t (Fin.last _))
    change result d.bottom reply _ = fallback (actual D w) (overflow D p.eval w) (s, _)
    rw [Program.bottom,out]
    have iff : overflow D p.eval w s ↔ p.eval w.length < r :=
      (correct (Fin.last _)).symm.trans lastBit
    simp only [fallback,iff,actual,Program.answer,d]
    rfl
  have same : (fun t => A.output (characteristic O) w t ≠ characteristic L w) =
      fun t => bad (f t) := by
    funext t
    rw [eq]
  have cnt : eventCount _ (fun t => bad (f t)) = eventCount _ bad := by
    rw [eventCount_card,eventCount_card,Nat.card_congr (f.subtypeEquivOfSubtype (p := bad))]
  rw [same,cnt,Fintype.card_congr f]
  exact seven_twelfths _ _ _ (err w) (tail w)

end NPOracle.RankTruncation
