import Theoretical.Rank.RankBatchClock
import Theoretical.Rank.RankProgramNP
import Theoretical.Hierarchy.Toda.TodaBatchModel
import Theoretical.Witness.WitnessProbability

namespace NPOracle.RankTruncation

open RawSATBatch BitOracleTime TodaExistential.Timed Polynomial BatchAdvice

theorem Program.exact_readout (D : Program) (valid : D.Valid) {p : Nat}
    (bound : ¬D.reaches (p+1)) (a : Transcript p)
    (ok : ∀ i, a i = true ↔ D.reaches (i.val+1)) :
    Bool.xor D.bottom (countBits a % 2 == 1) = D.answer := by
  obtain ⟨r,h⟩ := rank_exists _ _ _ valid
  have le : r ≤ p := by
    by_contra! lt
    exact bound ((threshold_iff h (Fin.last p)).mp ((last p r).mpr lt))
  have eq : countBits a = r := by
    cases p with
    | zero => simp [countBits,Nat.eq_zero_of_le_zero le]
    | succ p =>
      have e : a = thresholds p r :=
        funext fun i => Bool.eq_iff_iff.mpr ((ok i).trans (threshold_iff h i).symm)
      rw [e,count,min_eq_right le]
  rw [eq]
  exact (rank_output valid h).symm

variable (c p : Polynomial Nat) (D : Family c.eval)

/-- All tapes share the same NP language. Even a zero budget needs no sentinel. -/
theorem exact_batch (clock : Clocked D) (valid : Valid D)
    (bound : ∀ w t, ¬overflow D p.eval w t) :
    ∃ O, InNP O ∧ ∃ A : PolynomialSATBatchDecision,
      (∀ n, A.coins.eval n = c.eval n) ∧ ∀ w : List Bool,
      ∃ e : Transcript (A.coins.eval w.length) ≃ Transcript (c.eval w.length),
      ∀ t, (A.batch w t).length = p.eval w.length ∧
        A.output (characteristic O) w t = actual D w (e t) := by
  obtain ⟨O,np,hO⟩ := Uniform.batch clock (p := fun a => p.eval a.1.length)
    (fun a => valid a.1 a.2)
  let ask := fun (w : List Bool) (t : Transcript (c.eval w.length)) (i : Fin (p.eval w.length)) =>
    query (c := c.eval) w t i.val
  let finish := fun (w : List Bool) (t : Transcript (c.eval w.length)) (a : Transcript (p.eval w.length)) =>
    Bool.xor (D w t).bottom (countBits a % 2 == 1)
  have inst : ∃ A, Implements A c.eval p.eval ask finish := by
    refine assemble ⟨c,rfl⟩ ⟨p,rfl⟩ ask finish ?_ ?_
    · intro Y src w t i hw ht hi
      exact hi.unary.append (hw.pair ht)
    · intro Y src w t ans hw ht ha
      have base := Uniform.bottom clock (fun x => ⟨w x,t x⟩) (hw.pair ht)
      exact parity_writer base (hw.length.eval p) ans ha
  obtain ⟨A,coins,run⟩ := inst
  refine ⟨O,np,A,coins,fun w => ?_⟩
  obtain ⟨e,he⟩ := run w
  refine ⟨e,fun t => ?_⟩
  rw [(he t).1,List.length_ofFn,(he t).2]
  refine ⟨rfl,Program.exact_readout _ (valid w (e t)) (bound w (e t)) _ ?_⟩
  intro i
  simp only [characteristic,decide_eq_true_eq]
  exact hO ⟨w,e t⟩ i.castSucc

theorem exact_batch_bpp (clock : Clocked D) (valid : Valid D)
    (bound : ∀ w t, ¬overflow D p.eval w t) {L : List Bool → Prop}
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => actual D w t ≠ characteristic L w) ≤ Fintype.card (Transcript (c.eval w.length))) :
    InBPPNPBatch L := by
  obtain ⟨O,np,A,_,run⟩ := exact_batch c p D clock valid bound
  refine ⟨O,np,A,fun w => ?_⟩
  obtain ⟨e,he⟩ := run w
  let bad := fun t => actual D w t ≠ characteristic L w
  have h := err w
  simp only [fun t => (he t).2]
  rw [Fintype.card_congr e,eventCount_card,Nat.card_congr (e.subtypeEquivOfSubtype (p := bad))]
  rw [eventCount_card] at h
  exact h

end NPOracle.RankTruncation
