import Paper.ScoreBatchModel
import Theoretical.Rank.RankProgramNP
import Theoretical.Machines.BitOracle.BitChecks

namespace NPOracle.ScoreBatch

open BitEmit BitOracleTime RawSATBatch AdaptiveSATBlocks RankTruncation TodaExistential.Timed SATQueryCertificate

theorem oracle {c n l : Polynomial Nat} (D : Family c n l) (h : Clocked D) :
    ∃ O, InNP O ∧ ∀ w t (i : Fin (n.eval w.length * 3)),
      characteristic O (ThresholdEncoding.unary i.val ++ beforeInput w t) = (D w t).replies i := by
  let k := fun z : Sample c.eval => n.eval z.1.length * 3
  let src := seed c.eval
  obtain ⟨hw,ht⟩ := read_frame (s := src) (w := Sigma.fst) (r := fun z => List.ofFn z.2)
    (Writes.input src)
  have len := (hw.length.eval l).row k
  let test := fun z : Rows k =>
    let ij := finProdFinEquiv.symm z.2
    (D z.1.1 z.1.2).test ij.1 ij.2
  suffices ∃ O, InNP O ∧ ∀ z : Rows k, O (rowInput src k z) ↔ ∃ y, test z y by
    classical
    obtain ⟨O,np,spec⟩ := this
    refine ⟨O,np,fun w t i => Bool.eq_iff_iff.mpr ?_⟩
    simp only [characteristic,Instance.replies,decide_eq_true_eq]
    exact spec ⟨⟨w,t⟩,i⟩
  apply np_on_inputs len test
  intro X s u y hu hy
  have col := (Counts.column src k).pull u hu
  have left := Counts.prodLeft (i := fun x => (u x).2) col (Counts.constant _ 3)
  have right := Counts.prodRight (i := fun x => (u x).2) col (Counts.constant _ 3)
  obtain ⟨ok,out⟩ := h (fun x => (u x).1.1) (fun x => (u x).1.2)
    (fun x => (finProdFinEquiv.symm (u x).2).1) y
    ((hw.row k).pull u hu) ((ht.row k).pull u hu) left hy
  have all := right.equal (Counts.constant _ 0)
  have yes := right.equal (Counts.constant _ 2)
  exact ok.and ((all.or (out.beq yes)).check fun x => by simp)

variable {X : Type} {s : X → List Bool} {n : X → Nat}

theorem found_clock (hn : Counts s n) (r : ∀ x, Transcript (n x*3))
    (hr : Writes s (fun x => List.ofFn (r x))) (b : Bool) :
    Tests s (fun x => found (r x) b) := by
  have rows := Writes.subrow (bits := fun z : Rows n => r z.1) (Counts.constant _ 3)
    (hr.row n) (fun z => z.2) (Counts.column s n)
  let digit := fun j : Fin 3 => Tests.digit (f := fun z : Rows n => readTable (r z.1) z.2)
    rows (fun _ => j) (Counts.constant _ j.val)
  exact Tests.some hn (fun x i => uniqueAt (r x) i b)
    (((digit 0).and (digit (if b then 2 else 1))).and (digit (if b then 1 else 2)).not)

theorem decode_clock (hn : Counts s n) (r : ∀ x, Transcript (n x*3))
    (hr : Writes s (fun x => List.ofFn (r x))) (b : Bool) :
    Checks s (fun x => decode (r x) = some b) := by
  have yes := found_clock hn r hr true
  have no := found_clock hn r hr false
  cases b
  · refine (yes.not.and no).check fun x => ?_
    cases ht : found (r x) true <;> simp [decode,ht]
  · refine yes.check fun x => ?_
    cases ht : found (r x) true <;> cases hf : found (r x) false <;> simp [decode,ht,hf]

end NPOracle.ScoreBatch
