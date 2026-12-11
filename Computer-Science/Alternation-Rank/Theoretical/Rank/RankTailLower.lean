import Theoretical.Rank.RankBatchTail
import Theoretical.Hierarchy.Toda.TodaBatch

namespace NPOracle.RankTruncation

open BitOracleTime TodaExistential.Timed Polynomial RawSATBatch

variable {c : Polynomial Nat} (D : Family c.eval) (L : List Bool → Prop)

/-- A finite set of exceptional lengths can be covered by a constant
added to the rank budget. This constant does not enter the algorithm
as a test for the exceptional words. -/
theorem eventual_tail (clock : Clocked D) (valid : Valid D)
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => actual D w t ≠ characteristic L w) ≤ Fintype.card (Transcript (c.eval w.length)))
    (p : Polynomial Nat) (cut : Nat)
    (tail : ∀ w : List Bool, cut ≤ w.length → 6 * eventCount (Transcript (c.eval w.length))
      (overflow D p.eval w) ≤ Fintype.card (Transcript (c.eval w.length))) :
    InBPPNPBatch L := by
  obtain ⟨q,hq⟩ := Uniform.q clock |>.bound
  let cap := q.eval (2*cut + 1 + c.eval cut)
  apply tail_batch c (p + C (2^cap)) D L clock valid err
  intro w
  by_cases h : cut ≤ w.length
  · refine le_trans (Nat.mul_le_mul_left _ (eventCount_mono ?_)) (tail w h)
    intro t ht
    obtain ⟨r,hr⟩ := rank_exists _ _ _ (valid w t)
    have enough := hr.2 _ ht
    simp only [eval_add,eval_C] at enough
    obtain ⟨F,_,levels⟩ := rank_levels hr
    have step := levels ⟨p.eval w.length+1,Nat.lt_succ_of_le
      ((Nat.succ_le_succ (Nat.le_add_right _ _)).trans enough)⟩
    exact rank_monotone step.2.1 step.2.2.1
  · have small (t : Transcript (c.eval w.length)) : (D w t).q ≤ cap := by
      have len := hq ⟨w,t⟩
      simp only [seed,before_input_length] at len
      refine len.trans (nat_polynomial_eval_monotone q ?_)
      have le : c.eval w.length ≤ c.eval cut :=
        nat_polynomial_eval_monotone c (show w.length ≤ cut by omega)
      omega
    have empty (t) : ¬overflow D (p + C (2^cap)).eval w t := by
      intro ht
      have lt := (rank_bound (valid w t) ht).trans_le
        (Nat.pow_le_pow_right (by decide : 0 < 2) (small t))
      simp only [eval_add,eval_C] at lt
      omega
    have eq : overflow D (p + C (2^cap)).eval w = fun _ => False :=
      funext fun t => propext (iff_false_intro (empty t))
    rw [eq]
    simp [eventCount]

theorem frequent_overflow (clock : Clocked D) (valid : Valid D)
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => actual D w t ≠ characteristic L w) ≤ Fintype.card (Transcript (c.eval w.length)))
    (hard : ¬InBPPNPBatch L) (p : Polynomial Nat) (cut : Nat) :
    ∃ w : List Bool, cut ≤ w.length ∧ Fintype.card (Transcript (c.eval w.length)) <
      6 * eventCount (Transcript (c.eval w.length)) (overflow D p.eval w) := by
  by_contra! h
  exact hard (eventual_tail D L clock valid err p cut h)

theorem frequent_global (clock : Clocked D) (valid : Valid D)
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => actual D w t ≠ characteristic L w) ≤ Fintype.card (Transcript (c.eval w.length)))
    (hard : ¬InBPPNPBatch L) (p : Polynomial Nat) (cut : Nat) :
    ∃ w : List Bool, cut ≤ w.length ∧ Fintype.card (Transcript (c.eval w.length)) <
      6 * eventCount (Transcript (c.eval w.length)) (fun t =>
        RankAtLeast (D w t).graph (D w t).output (topSystem (D w t).q) (p.eval w.length+1)) := by
  obtain ⟨w,long,large⟩ := frequent_overflow D L clock valid err hard p cut
  refine ⟨w,long,large.trans_le (Nat.mul_le_mul_left _ (eventCount_mono ?_))⟩
  intro t ht
  exact rank_monotone (fun _ _ _ => trivial) ht

open BitOracleCount

theorem parity_overflow (clock : Clocked D) (valid : Valid D)
    (err : ∀ w : List Bool, 3 * eventCount (Transcript (c.eval w.length))
      (fun t => actual D w t ≠ characteristic parityLanguage w) ≤ Fintype.card (Transcript (c.eval w.length)))
    (sep : InPH ≠ InBPPNP) (p : Polynomial Nat) (cut : Nat) :
    ∃ w : List Bool, cut ≤ w.length ∧ Fintype.card (Transcript (c.eval w.length)) <
      6 * eventCount (Transcript (c.eval w.length)) (overflow D p.eval w) := by
  apply frequent_overflow D parityLanguage clock valid err _ p cut
  intro h
  obtain ⟨a,b⟩ := batch_equalities h
  exact sep (a.trans b)

end NPOracle.RankTruncation
