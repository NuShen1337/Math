import Paper.ScoreBatchClock
import Theoretical.Machines.Core.WordBatch
import Paper.ScoreVectorModel

namespace NPOracle.ScoreBatch

open BitEmit BitOracleTime RawSATBatch AdaptiveSATBlocks RankTruncation TodaExistential.Timed

variable {u c n l : Polynomial Nat} (D : VectorFamily u c n l)

theorem vector_oracle (h : VectorClocked D) :
    ∃ O, InNP O ∧ ∀ w t (j : Fin (u.eval w.length)) (a : Fin (n.eval w.length * 3)),
      characteristic O (ThresholdEncoding.unary (finProdFinEquiv (j,a)).val ++ beforeInput w t) =
        (D w j t).replies a := by
  let k := fun z : Sample c.eval => u.eval z.1.length * (n.eval z.1.length * 3)
  let src := seed c.eval
  obtain ⟨hw,ht⟩ := read_frame (s := src) (w := Sigma.fst) (r := fun z => List.ofFn z.2)
    (Writes.input src)
  let test := fun z : Rows k =>
    let ja := finProdFinEquiv.symm z.2
    let ib := finProdFinEquiv.symm ja.2
    (D z.1.1 ja.1 z.1.2).test ib.1 ib.2
  suffices ∃ O, InNP O ∧ ∀ z : Rows k, O (rowInput src k z) ↔ ∃ y, test z y by
    obtain ⟨O,np,spec⟩ := this
    refine ⟨O,np,fun w t j a => Bool.eq_iff_iff.mpr ?_⟩
    have e := spec ⟨⟨w,t⟩,finProdFinEquiv (j,a)⟩
    simp only [test,Equiv.symm_apply_apply] at e
    simp only [characteristic,Instance.replies,decide_eq_true_eq]
    exact e
  apply np_on_inputs ((hw.length.eval l).row k) test
  intro X s v y hv hy
  have word := (hw.row k).pull v hv
  have idx := (Counts.column src k).pull v hv
  have size := (word.length.eval n).mul (Counts.constant _ 3)
  have col := Counts.prodLeft (i := fun x => (v x).2) idx size
  have sub := Counts.prodRight (i := fun x => (v x).2) idx size
  let a := fun x => (finProdFinEquiv.symm (v x).2).2
  have left := Counts.prodLeft (i := a) sub (Counts.constant _ 3)
  have right := Counts.prodRight (i := a) sub (Counts.constant _ 3)
  obtain ⟨ok,out⟩ := h (fun x => (v x).1.1) (fun x => (finProdFinEquiv.symm (v x).2).1)
    (fun x => (v x).1.2) (fun x => (finProdFinEquiv.symm (a x)).1) y
    word col ((ht.row k).pull v hv) left hy
  have all := right.equal (Counts.constant _ 0)
  have yes := right.equal (Counts.constant _ 2)
  exact ok.and ((all.or (out.beq yes)).check fun x => by simp [a])

/-- All columns share a tape. Their two flags are kept separate, in false/true order. -/
theorem vector_batch (h : VectorClocked D) :
    ∃ O, InNP O ∧ ∃ ask post,
      WordBatch c (fun i => u.eval i * (n.eval i * 3)) ask post ∧
      ∀ w t, post w t (fun i => characteristic O (ask w t i)) =
        vectorWord (fun j => (D w j t).replies) := by
  obtain ⟨O,np,spec⟩ := vector_oracle D h
  refine ⟨O,np,(fun w t i => ThresholdEncoding.unary i.val ++ beforeInput w t),
    (fun _ _ ans => vectorWord (readTable ans)),?_,?_⟩
  · have len := (Writes.input (id : List Bool → List Bool)).length
    refine compile_words c ((len.eval u).mul ((len.eval n).mul (Counts.constant _ 3))) _ _ ?_ ?_
    · intro X s w t i hw ht hi
      exact hi.unary.append (hw.pair ht)
    · intro X s w t ans hw _ ha
      let m := fun x => u.eval (w x).length
      have width := hw.length.eval n
      have rows := Writes.subrow (bits := fun z : Rows m => ans z.1)
        ((width.row m).mul (Counts.constant _ 3)) (ha.row m) (fun z => z.2) (Counts.column s m)
      let flags := fun b => found_clock (width.row m)
        (fun z => readTable (ans z.1) z.2) rows b
      exact Writes.rows (hw.length.eval u)
        (fun x j => [found (readTable (ans x) j) false,found (readTable (ans x) j) true])
        (Writes.append (flags false) (flags true))
  · intro w t
    apply congrArg vectorWord
    funext j a
    exact spec w t j a

end NPOracle.ScoreBatch
