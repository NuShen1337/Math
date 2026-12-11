import Theoretical.Hierarchy.Advice.ShiftBatchClock
import Theoretical.Hierarchy.Advice.ShiftBatchCover

namespace NPOracle.TodaExistential.Timed

open BitEmit SATQueryCertificate RawSATBatch BitOracleTime

namespace ShiftBatch

open BitOracleCount

theorem clocked (G : Generator) (p : Polynomial Nat) : (reduce G p).Clocked := by
  have h := (Writes.input (id : List Bool → List Bool)).length.eval p
  refine ⟨(height h).mul (width h),width h,(height h).mul (repetitions h),?_,?_⟩
  · let B := reduce G p
    let Z := Rows B.num
    let d := fun z : Z => p.eval z.1.1.length
    obtain ⟨hw,hxy⟩ := read_frame (w := fun z : Z => z.1.1)
      (r := fun z => frame (List.ofFn z.1.2.1) (List.ofFn z.1.2.2))
      ((Writes.input B.request).row B.num)
    obtain ⟨hx,hy⟩ := read_frame (w := fun z : Z => List.ofFn z.1.2.1)
      (r := fun z => List.ofFn z.1.2.2) hxy
    have hd : Counts (rowInput B.request B.num) d := hw.length.eval p
    have col := Counts.column B.request B.num
    let k := fun z : Z => (show Fin (rows (d z) * trials (d z)) from z.2)
    have i := Counts.prodLeft (m := fun z => rows (d z)) (i := k) col (repetitions hd)
    have j := Counts.prodRight (m := fun z => rows (d z)) (i := k) col (repetitions hd)
    have tape := offset_writer hd (fun z => z.1.2.1) (fun z => z.1.2.2)
      (fun z => (finProdFinEquiv.symm (k z)).1) (fun z => (finProdFinEquiv.symm (k z)).2)
      hx hy i j
    exact (hw.pair tape).map (g := G.generate) ⟨G,rfl⟩
  · let B := reduce G p
    obtain ⟨hw,hbr⟩ := read_frame (w := fun z : B.Output => z.1)
      (r := fun z => z.2.1 :: List.ofFn z.2.2) (Writes.input B.reply)
    exact decision_writer (hw.length.eval p) (b := fun z => z.2.1) hbr.head
      (fun z => z.2.2) (hbr.drop (Counts.constant _ 1))

theorem of_random {L O : List Bool → Prop} (h : RandomQuery.RandomReduction L O) :
    ∃ B : ShiftBatch, B.Clocked ∧ B.Both O L := by
  obtain ⟨G,p,good⟩ := h
  exact ⟨reduce G p,clocked G p,both G p good⟩

/-- The shift strings work for one claimed answer precisely when it
is correct. A single batch of parity queries suffices for the matrix. -/
theorem of_ph {L : List Bool → Prop} (hl : InPH L) :
    ∃ B : ShiftBatch, B.Clocked ∧ B.Both parityLanguage L :=
  of_random (random_parity hl)

end ShiftBatch

end NPOracle.TodaExistential.Timed
