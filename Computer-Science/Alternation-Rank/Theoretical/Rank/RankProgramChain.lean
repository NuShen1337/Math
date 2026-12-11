import Theoretical.Rank.RankProgramLocal

namespace NPOracle.RankTruncation

open BitEmit AdaptiveSATBlocks

namespace Uniform

variable {A X : Type} {s : A → List Bool} {D : A → Program} (M : Uniform s D)
  {t : X → List Bool} (u : X → A) (src : Writes t (fun x => s (u x)))

include M src

theorem zero : Writes t (fun x => List.ofFn (zeroTranscript (D (u x)).q)) :=
  Writes.digits (M.q.pull u src) (fun x => zeroTranscript (D (u x)).q) (Tests.fixed _ false)

theorem bottom : Tests t (fun x => (D (u x)).bottom) :=
  M.output u (fun x => zeroTranscript (D (u x)).q) src (M.zero u src)

variable {r : X → Nat}

theorem chain (hr : Counts t r) (v : ∀ x, Transcript (r x * (D (u x)).q))
    (hv : Writes t (fun x => List.ofFn (v x))) :
    Checks t (fun x => TranscriptChain (D (u x)).graph (readTable (v x))) := by
  let l := fun z : Rows r => r z.1
  let Z := Rows l
  let i := fun z : Z => z.1.2
  let j := fun z : Z => z.2
  have left := (Counts.column t r).row l
  have right := Counts.column (rowInput t r) l
  have row := fun (f : ∀ z : Z, Fin (r z.1.1)) (hf : Counts (rowInput (rowInput t r) l)
      (fun z => (f z).val)) => Writes.subrow (m := fun z : Z => r z.1.1)
    (((M.q.pull u src).row r).row l) (bits := fun z => v z.1.1)
    ((hv.row r).row l) f hf
  have cmp := M.compatible (fun z : Z => u z.1.1) ((src.row r).row l)
    (fun z => readTable (v z.1.1) (i z)) (fun z => readTable (v z.1.1) (j z))
    (row i left) (row j right)
  let check := fun x (a b : Fin (r x)) => a.val < b.val →
    Compatible (D (u x)).graph (readTable (v x) a) (readTable (v x) b)
  exact Checks.all hr (fun x a => ∀ b, check x a b)
    (Checks.all (hr.row r) (fun z => check z.1 z.2) ((left.check_lt right).imp cmp))

theorem flips (hr : Counts t r) (v : ∀ x, Transcript ((r x+1) * (D (u x)).q))
    (hv : Writes t (fun x => List.ofFn (v x))) :
    Checks t (fun x => Alternates (D (u x)).output (readTable (v x))) := by
  have col := Counts.column t r
  have row := fun (f : ∀ z : Rows r, Fin (r z.1 + 1)) (hf : Counts (rowInput t r)
      (fun z => (f z).val)) => Writes.subrow (m := fun z : Rows r => r z.1+1)
    ((M.q.pull u src).row r) (bits := fun z => v z.1) (hv.row r) f hf
  have earlier := M.output (fun z : Rows r => u z.1)
    (fun z => readTable (v z.1) z.2.castSucc) (src.row r) (row (fun z => z.2.castSucc) col)
  have later := M.output (fun z : Rows r => u z.1)
    (fun z => readTable (v z.1) z.2.succ) (src.row r)
    (row (fun z => z.2.succ) (col.add (Counts.constant _ 1)))
  exact Checks.all hr (fun x i =>
    (D (u x)).output (readTable (v x) i.castSucc) ≠ (D (u x)).output (readTable (v x) i.succ))
    (earlier.differs later)

theorem bits (hr : Counts t r) :
    Counts t (fun x => (D (u x)).bits (r x)) := by
  have q := M.q.pull u src
  have k := hr.add (Counts.constant _ 1)
  exact (k.mul q).add (k.mul (q.mul (M.size.pull u src)))

theorem check (hr : Counts t r) (e : ∀ x, Transcript ((D (u x)).bits (r x)))
    (he : Writes t (fun x => List.ofFn (e x))) :
    Checks t (fun x => (D (u x)).accepts (r x) (e x)) := by
  let k := fun x => r x+1
  let q := fun x => (D (u x)).q
  let l := fun x => q x * (D (u x)).size
  have hk := hr.add (Counts.constant _ 1)
  have hq := M.q.pull u src
  have hl := hq.mul (M.size.pull u src)
  let z := fun x => readPair (m := k x*q x) (n := k x*l x) (e x)
  let v := fun x => (z x).1
  let y := fun x => (z x).2
  obtain ⟨hv,hy⟩ := Writes.blocks (n := fun x => k x*l x) (bits := e) (hk.mul hq) he
  have h0 := Writes.subrow (m := k) hq (bits := v) hv (fun _ => 0) (Counts.constant _ 0)
  have init : Checks t (fun x => readTable (v x) 0 = zeroTranscript (q x)) :=
    (h0.equalWord (M.zero u src)).check fun _ =>
      decide_eq_true_iff.trans List.ofFn_injective.eq_iff
  have a := M.flips u src hr v hv
  have c := M.chain u src hk v hv
  have col := Counts.column t k
  have vrow := Writes.subrow (m := fun z : Rows k => k z.1) (hq.row k)
    (bits := fun z => v z.1) (hv.row k) (fun z => z.2) col
  have yrow := Writes.subrow (m := fun z : Rows k => k z.1) (hl.row k)
    (bits := fun z => y z.1) (hy.row k) (fun z => z.2) col
  have one := M.certificates (fun z : Rows k => u z.1) (src.row k)
    (fun z => readTable (v z.1) z.2) (fun z => readTable (y z.1) z.2) vrow yrow
  have all := Checks.all hk (fun x j => ∀ i, readTable (v x) j i = true →
    (D (u x)).verify i (history (readTable (v x) j) i) (readTable (readTable (y x) j) i) = true) one
  exact init.and (a.and (c.and all))

end Uniform

end NPOracle.RankTruncation
