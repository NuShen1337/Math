import Paper.ScoreMachineCorrect
import Paper.ScoreThresholdClock
import Theoretical.Rank.RankProgramNP

namespace NPOracle.ScoreMachine

open RankTruncation BitEmit BitOracleTime RawSATBatch AdaptiveSATBlocks

open TodaExistential.Timed

variable {c m : Polynomial Nat} {D : Family c.eval} (g : Output c m D) (p : Polynomial Nat)

theorem np_queries (clock : Clocked D) (out : OutputClock g) :
    ∃ O, InNP O ∧ ∀ w t (i : Fin (p.eval w.length+1)) (j : Fin (m.eval w.length+1)),
      characteristic O (ThresholdEncoding.unary (finProdFinEquiv (i,j)).val ++ beforeInput w t) = true ↔
        ∃ e, pass (D w t) (g w t) i j e := by
  let k := fun a : Sample c.eval => size p m a.1.length
  let s := rowInput (seed c.eval) k
  let pair := fun z : Rows k => (finProdFinEquiv.symm z.2 :
    Fin (p.eval z.1.1.length+1) × Fin (m.eval z.1.1.length+1))
  let test := fun z : Rows k => pass (D z.1.1 z.1.2) (g z.1.1 z.1.2) (pair z).1 (pair z).2
  have src := (Writes.input (seed c.eval)).row k
  obtain ⟨word,-⟩ := read_frame (s := s) (w := fun z => z.1.1)
    (r := fun z => List.ofFn z.1.2) src
  have col := Counts.column (seed c.eval) k
  have width := (word.length.eval m).add (Counts.constant s 1)
  have left := Counts.prodLeft (m := fun z : Rows k => p.eval z.1.1.length+1)
    (i := fun z => z.2) col width
  have right := Counts.prodRight (m := fun z : Rows k => p.eval z.1.1.length+1)
    (i := fun z => z.2) col width
  have M : Uniform (seed c.eval) (fun z => D z.1 z.2) := clock
  have timed : ∀ {X : Type} {t : X → List Bool} (u : X → Rows k)
      (e : ∀ x, Transcript (D (u x).1.1 (u x).1.2).recordBits),
      Writes t (fun x => s (u x)) → Writes t (fun x => List.ofFn (e x)) →
      Checks t (fun x => test (u x) (e x)) := by
    intro X t u e hw he
    let v := fun x => (u x).1
    have base := src.pull u hw
    have data := M.record_vector v base e he
    have valid := M.record_check v base e he
    have large := M.threshold_check v base e he (left.pull u hw)
    have result := out v _ base data
    have full : Writes t (fun x => List.ofFn (flags (D (v x).1 (v x).2) (g (v x).1 (v x).2)
        ((D (v x).1 (v x).2).recordVector (e x)))) := by
      refine ((Writes.fixed t [true]).append result).eq fun x => ?_
      simp [flags,List.ofFn_succ]
    have bit := Tests.digit full (fun x => (pair (u x)).2) (right.pull u hw)
    exact valid.and (large.and bit.isTrue)
  obtain ⟨O,np,ok⟩ := np_on_inputs (M.record_length.row k) test timed
  refine ⟨O,np,fun w t i j => ?_⟩
  have h := ok ⟨⟨w,t⟩,finProdFinEquiv (i,j)⟩
  simp only [test,pair,Equiv.symm_apply_apply] at h
  exact (@decide_eq_true_iff _ (Classical.propDecidable _)).trans h

end NPOracle.ScoreMachine
