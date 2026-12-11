import Theoretical.Machines.BitOracle.BitChecks
import Theoretical.Rank.RankProgram

namespace NPOracle.RankTruncation

open BitEmit AdaptiveSATBlocks

namespace Uniform

variable {A X : Type} {s : A → List Bool} {D : A → Program} (M : Uniform s D)
  {t : X → List Bool} (u : X → A) (src : Writes t (fun x => s (u x)))

include M src

theorem local_le (i : ∀ x, Fin (D (u x)).q) (hi : Counts t (fun x => (i x).val))
    (v w : ∀ x, History (i x)) (hv : Writes t (fun x => List.ofFn (v x)))
    (hw : Writes t (fun x => List.ofFn (w x))) :
    Checks t (fun x => LocalLE (D (u x)).graph (i x) (v x) (w x)) := by
  let n := fun x => (i x).val
  let ix := fun z : Rows n => i z.1
  let j := fun z : Rows n => z.2
  have col := Counts.column t n
  obtain ⟨pos,neg⟩ := M.signs (fun z : Rows n => u z.1) ix j (src.row n) (hi.row n) col
  have left := (Tests.digit (f := fun z : Rows n => v z.1) (hv.row n) j col).isTrue
  have right := (Tests.digit (f := fun z : Rows n => w z.1) (hw.row n) j col).isTrue
  exact Checks.all hi (fun x l =>
    ((D (u x)).graph.pos (i x) l → v x l = true → w x l = true) ∧
    ((D (u x)).graph.neg (i x) l → w x l = true → v x l = true))
    ((pos.imp (left.imp right)).and (neg.imp (right.imp left)))

theorem compatible (v w : ∀ x, Transcript (D (u x)).q)
    (hv : Writes t (fun x => List.ofFn (v x))) (hw : Writes t (fun x => List.ofFn (w x))) :
    Checks t (fun x => Compatible (D (u x)).graph (v x) (w x)) := by
  let q := fun x => (D (u x)).q
  let i := fun z : Rows q => z.2
  have col := Counts.column t q
  have left := (Tests.digit (f := fun z : Rows q => v z.1) (hv.row q) i col).isTrue
  have right := (Tests.digit (f := fun z : Rows q => w z.1) (hw.row q) i col).isTrue
  have cmp := M.local_le (fun z : Rows q => u z.1) (src.row q) i col
    (fun z => history (v z.1) z.2) (fun z => history (w z.1) z.2)
    (Writes.history (v := fun z : Rows q => v z.1) (hv.row q) i col)
    (Writes.history (v := fun z : Rows q => w z.1) (hw.row q) i col)
  exact Checks.all (M.q.pull u src) (fun x k => v x k = true →
    LocalLE (D (u x)).graph k (history (v x) k) (history (w x) k) → w x k = true)
    (left.imp (cmp.imp right))

theorem certificates (v : ∀ x, Transcript (D (u x)).q)
    (y : ∀ x, Transcript ((D (u x)).q * (D (u x)).size))
    (hv : Writes t (fun x => List.ofFn (v x))) (hy : Writes t (fun x => List.ofFn (y x))) :
    Checks t (fun x => ∀ i, v x i = true →
      (D (u x)).verify i (history (v x) i) (readTable (y x) i) = true) := by
  let q := fun x => (D (u x)).q
  let i := fun z : Rows q => z.2
  have col := Counts.column t q
  have yes := (Tests.digit (f := fun z : Rows q => v z.1) (hv.row q) i col).isTrue
  have proof := Writes.subrow (m := fun z : Rows q => q z.1) ((M.size.pull u src).row q)
    (bits := fun z => y z.1) (hy.row q) i col
  have check := M.verify (fun z : Rows q => u z.1) i
    (fun z => history (v z.1) z.2) (fun z => readTable (y z.1) z.2)
    (src.row q) col (Writes.history (v := fun z : Rows q => v z.1) (hv.row q) i col) proof
  exact Checks.all (M.q.pull u src) (fun x k => v x k = true →
    (D (u x)).verify k (history (v x) k) (readTable (y x) k) = true) (yes.imp check.isTrue)

end Uniform

end NPOracle.RankTruncation
