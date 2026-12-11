import Theoretical.Rank.RankBatchExact
import Theoretical.Machines.Core.WordBatch
import Paper.ScoreVectorModel

namespace NPOracle.RankTruncation.Vector

open BitEmit RawSATBatch BitOracleTime AdaptiveSATBlocks ThresholdEncoding
  TodaExistential.Timed BatchAdvice Polynomial

variable (c d p : Polynomial Nat)

variable (D : Positions c d → Program)

/-- One row per output bit and exactly p threshold queries per row.
The output bits share both the original tape and one uniform NP language. -/
theorem exact_vector (clock : Uniform (input c d) D)
    (valid : ∀ z, (D z).Valid)
    (bound : ∀ z, ¬(D z).reaches (p.eval z.1.1.length + 1)) :
    WordBatch c (fun n => d.eval n * p.eval n) (ask c d p) (finish c d p D) ∧
    ∃ O, InNP O ∧ ∀ w t,
      finish c d p D w t (fun i => characteristic O (ask c d p w t i)) =
        List.ofFn fun i : Fin (d.eval w.length) => (D ⟨⟨w,t⟩,i⟩).answer := by
  constructor
  · have len := (Writes.input (id : List Bool → List Bool)).length
    refine compile_words c ((len.eval d).mul (len.eval p)) _ _ ?_ ?_
    · intro Y src w t i hw ht hi
      have width := hw.length.eval p
      have row := Counts.prodLeft (i := i) hi width
      have col := Counts.prodRight (i := i) hi width
      exact col.unary.append (row.unary.append (hw.pair ht))
    · intro Y src w t a hw ht ha
      let n := fun y => d.eval (w y).length
      have idx := Counts.column src n
      have base := Uniform.bottom clock
        (fun z : Rows n => ⟨⟨w z.1,t z.1⟩,z.2⟩)
        (idx.unary.append ((hw.pair ht).row n))
      have width := (hw.length.eval p).row n
      have row := Writes.subrow width (bits := fun z => a z.1) (ha.row n)
        (fun z => z.2) idx
      unfold finish
      exact Writes.digits (hw.length.eval d) _ (parity_writer base width _ row)
  · obtain ⟨O,np,hO⟩ := Uniform.batch clock (p := fun z => p.eval z.1.1.length) valid
    refine ⟨O,np,fun w t => ?_⟩
    unfold finish
    apply congrArg List.ofFn
    funext i
    let z : Positions c d := ⟨⟨w,t⟩,i⟩
    refine Program.exact_readout _ (valid z) (bound z) _ ?_
    intro j
    have e : ask c d p w t (finProdFinEquiv (i,j)) = unary j.val ++ input c d z := by
      unfold ask
      rw [Equiv.symm_apply_apply]
      rfl
    change characteristic O (ask c d p w t (finProdFinEquiv (i,j))) = true ↔ _
    rw [e]
    simp only [characteristic,decide_eq_true_eq]
    exact hO z j.castSucc


end NPOracle.RankTruncation.Vector

