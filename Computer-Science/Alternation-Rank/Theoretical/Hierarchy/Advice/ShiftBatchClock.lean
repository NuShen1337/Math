import Theoretical.Hierarchy.Advice.ShiftBatchModel
import Theoretical.Machines.BitOracle.BitBlockRows
import Theoretical.Hierarchy.Toda.TodaUniform

namespace NPOracle.TodaExistential.Timed

open BitEmit SATQueryCertificate RawSATBatch BitOracleTime

namespace ShiftBatch

open AdaptiveSATBlocks

variable {A : Type} {s : A → List Bool} {d : A → Nat}

theorem repetitions (h : Counts s d) : Counts s (fun a => trials (d a)) :=
  (Counts.constant s 2).mul (h.add (Counts.constant s 100))

theorem width (h : Counts s d) : Counts s (fun a => span (d a)) :=
  (repetitions h).mul h

theorem height (h : Counts s d) : Counts s (fun a => rows (d a)) :=
  (width h).add (Counts.constant s 1)

theorem offset_writer (hd : Counts s d)
    (x : ∀ a, Transcript (rows (d a) * span (d a))) (y : ∀ a, Transcript (span (d a)))
    (i : ∀ a, Fin (rows (d a))) (j : ∀ a, Fin (trials (d a)))
    (hx : Writes s (fun a => List.ofFn (x a))) (hy : Writes s (fun a => List.ofFn (y a)))
    (hi : Counts s (fun a => (i a).val)) (hj : Counts s (fun a => (j a).val)) :
    Writes s (fun a => List.ofFn (offset (x a) (y a) (i a) (j a))) := by
  have r := Writes.subrow (width hd) (bits := x) hx i hi
  have l := Writes.subrow hd (bits := y) hy j hj
  have m := Writes.subrow hd (bits := fun a => readTable (x a) (i a)) r j hj
  apply Writes.digits hd
  have col := Counts.column s d
  exact (Tests.digit (f := fun a : Rows d => readTable (y a.1) (j a.1)) (l.row d)
    (fun a => a.2) col).xor (Tests.digit (f := fun a : Rows d =>
    readTable (readTable (x a.1) (i a.1)) (j a.1)) (m.row d) (fun a => a.2) col)

theorem majority (hd : Counts s d) {b : A → Bool} (hb : Tests s b)
    (f : ∀ a, Transcript (trials (d a))) (hf : Writes s (fun a => List.ofFn (f a))) :
    Tests s (fun a => decide (d a+100 < ∑ j, if f a j == b a then 1 else 0)) := by
  let r := fun a => trials (d a)
  have digit := Tests.digit (f := fun z : Rows r => f z.1) (hf.row r)
    (fun z => z.2) (Counts.column s r)
  have bit : Tests (rowInput s r) (fun z => b z.1) := Writes.row hb r
  exact (hd.add (Counts.constant s 100)).lt
    ((repetitions hd).filter (fun a j => f a j == b a) (digit.beq bit))

theorem decision_writer (hd : Counts s d) {b : A → Bool} (hb : Tests s b)
    (f : ∀ a, Transcript (rows (d a) * trials (d a)))
    (hf : Writes s (fun a => List.ofFn (f a))) :
    Tests s (fun a => decision (d a) (b a) (f a)) := by
  let r := fun a => rows (d a)
  have data := Writes.subrow (m := fun z : Rows r => r z.1) ((repetitions hd).row r)
    (bits := fun z => f z.1) (hf.row r) (fun z => z.2) (Counts.column s r)
  have eval := majority (hd.row r) (b := fun z => b z.1) (Writes.row hb r)
    (fun z => readTable (f z.1) z.2) data
  refine (Tests.some (height hd) (fun a i => decide (d a+100 <
    ∑ j, if readTable (f a) i j == b a then 1 else 0)) eval).same fun a => ?_
  simp [decision]

end ShiftBatch

end NPOracle.TodaExistential.Timed
