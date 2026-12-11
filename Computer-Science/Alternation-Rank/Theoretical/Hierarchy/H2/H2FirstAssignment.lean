import Theoretical.Hierarchy.H2.H2DeterministicAdvice
import Mathlib.Order.PiLex

namespace NPOracle.H2Closure.FirstAssignment

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch BinaryResidue
  TodaExistential.Timed BitOracleCount H2Lowness AdaptiveSATBlocks BatchAdvice

noncomputable section

variable {k : Nat} {Z : Type} {s : Z → List Bool} {m : Z → Nat}

def earlier (x y : Transcript k) : Bool :=
  decide (∃ i, (∀ j, j < i → x j = y j) ∧ x i = false ∧ y i = true)

theorem earlier_iff (x y : Transcript k) : earlier x y = true ↔ toLex x < toLex y := by
  rw [earlier, decide_eq_true_eq]
  change _ ↔ ∃ i, (∀ j, j < i → x j = y j) ∧ x i < y i
  refine exists_congr fun i => and_congr_right fun _ => ?_
  cases x i <;> cases y i <;> decide

theorem earlier_timed (hm : Counts s m) (x y : ∀ z, Transcript (m z))
    (hx : Writes s (fun z => List.ofFn (x z))) (hy : Writes s (fun z => List.ofFn (y z))) :
    Tests s (fun z => earlier (x z) (y z)) := by
  let n := fun a : Rows m => m a.1
  let atBit := fun z (i : Fin (m z)) =>
    decide (∀ j, j < i → x z j = y z j) && (!x z i && y z i)
  refine (Tests.some hm atBit ?_).same ?_
  · have ci := Counts.column s m
    have cj := Counts.column (rowInput s m) n
    have xj := Tests.digit (f := fun a : Rows n => x a.1.1) ((hx.row m).row n) (fun a => a.2) cj
    have yj := Tests.digit (f := fun a : Rows n => y a.1.1) ((hy.row m).row n) (fun a => a.2) cj
    have same := Tests.every (hm.row m) (fun a j =>
      !(decide (j < a.2)) || (x a.1 j == y a.1 j)) ((cj.lt (ci.row n)).not.or (xj.beq yj))
    have xi := Tests.digit (f := fun a : Rows m => x a.1) (hx.row m) (fun a => a.2) ci
    have yi := Tests.digit (f := fun a : Rows m => y a.1) (hy.row m) (fun a => a.2) ci
    refine (same.and (xi.not.and yi)).same fun a => ?_
    simp only [atBit, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq,
      ← imp_iff_not_or]
  · intro z
    simp [atBit, earlier]

def offset (r x : Transcript k) : Transcript k := fun i => Bool.xor (r i) (x i)

theorem offset_injective (r : Transcript k) : Function.Injective (offset r) := by
  intro x y h
  funext i
  have e := congrFun h i
  simp only [offset] at e
  cases hr : r i <;> simp [hr] at e <;> exact e

theorem offset_timed (hm : Counts s m) (r x : ∀ z, Transcript (m z))
    (hr : Writes s (fun z => List.ofFn (r z))) (hx : Writes s (fun z => List.ofFn (x z))) :
    Writes s (fun z => List.ofFn (offset (r z) (x z))) := by
  apply Writes.digits hm
  have i := Counts.column s m
  exact (Tests.digit (f := fun z : Rows m => r z.1) (hr.row m) (fun z => z.2) i).xor
    (Tests.digit (f := fun z : Rows m => x z.1) (hx.row m) (fun z => z.2) i)

def test (q : List Bool) (r : Transcript k) (i : Fin k) (x y : Transcript k) :=
  (paddedCircuit k q).eval x && x i && !((paddedCircuit k q).eval y && earlier (offset r y) (offset r x))

def bit (q : List Bool) (r : Transcript k) (i : Fin k) := ∃ x, ∀ y, test q r i x y = true

/-- Use the sampling tape to choose the origin of the lexicographic order.
All bit questions refer to the same least satisfying assignment.
This prevents mixing incompatible witnesses from different queries. -/
theorem coherent (q : List Bool) (r : Transcript k) (sat : ∃ x, (paddedCircuit k q).eval x = true) :
    ∃ x, (paddedCircuit k q).eval x = true ∧ ∀ i : Fin k, bit q r i ↔ x i = true := by
  classical
  let F := Finset.univ.filter fun x : Transcript k => (paddedCircuit k q).eval x = true
  have ne : F.Nonempty := by
    obtain ⟨x, hx⟩ := sat
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  obtain ⟨x, hx, least⟩ := F.exists_min_image (fun z => toLex (offset r z)) ne
  have good := (Finset.mem_filter.mp hx).2
  refine ⟨x, good, fun i => ?_⟩
  simp only [bit, test, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    ne_eq, earlier_iff, not_and]
  constructor
  · rintro ⟨y, h⟩
    have a := h x
    have eq := le_antisymm (least y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.1.1⟩))
      (le_of_not_gt (a.2 good))
    exact offset_injective r (toLex.injective eq.symm) ▸ a.1.2
  · intro hi
    exact ⟨x, fun y => ⟨⟨good, hi⟩, fun hy =>
      not_lt.mpr (least y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩))⟩⟩

theorem prefer (q : List Bool) (r : Transcript k) (sat : (paddedCircuit k q).eval r = true)
    (i : Fin k) : bit q r i ↔ r i = true := by
  have first (y : Transcript k) : earlier (offset r y) (offset r r) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨l, _, _, h₁⟩ := of_decide_eq_true h
    simp [offset] at h₁
  refine ⟨?_, fun hi => ⟨r, fun y => by simp [test, sat, hi, first]⟩⟩
  rintro ⟨z, hz⟩
  have ne : ¬toLex (offset r r) < toLex (offset r z) := by
    intro h
    have a := hz r
    simp [test, sat, (earlier_iff _ _).mpr h] at a
  have le : toLex (offset r r) ≤ toLex (offset r z) := by
    apply le_of_not_gt
    intro h
    exact Bool.eq_false_iff.mp (first z) ((earlier_iff _ _).mpr h)
  have eq := offset_injective r (toLex.injective (le_antisymm le (le_of_not_gt ne)))
  exact eq.symm ▸ (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (hz r)).1).2

/-- The input gives the query, a preferred assignment and the requested bit. -/
def code (q : BoundedWord k) (r : Transcript k) (i : Fin k) :=
  frame q.val (frame (List.ofFn r) (List.replicate i.val true))

def cap (k : Nat) := 5 * k + 2

theorem bounds (q : BoundedWord k) (r : Transcript k) (i : Fin k) :
    k ≤ (Polynomial.X : Polynomial Nat).eval (code q r i).length ∧ (code q r i).length ≤ cap k := by
  have hw := q.property
  simp only [code, cap, frame, ThresholdEncoding.unary, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil, List.length_ofFn, eval_X]
  omega

theorem code_timed (q : ∀ z, BoundedWord (m z))
    (r : ∀ z, Transcript (m z)) (i : ∀ z, Fin (m z)) (hq : Writes s (fun z => (q z).val))
    (hr : Writes s (fun z => List.ofFn (r z))) (hi : Counts s (fun z => (i z).val)) :
    Writes s (fun z => code (q z) (r z) (i z)) :=
  (hq.length.unary.append hq).append ((hr.length.unary.append hr).append hi)

structure Data where
  k : Nat
  q : BoundedWord k
  r : Transcript k
  i : Fin k
  x : Transcript ((Polynomial.X : Polynomial Nat).eval (code q r i).length)
  y : Transcript ((Polynomial.X : Polynomial Nat).eval (code q r i).length)

def source (d : Data) := beforeInput (beforeInput (code d.q d.r d.i) d.x) d.y

theorem machine :
    Tests source (fun d => test d.q.val d.r d.i
      (padCoinPrefix (bounds d.q d.r d.i).1 d.x) (padCoinPrefix (bounds d.q d.r d.i).1 d.y)) := by
  obtain ⟨inp, hy⟩ := read_frame (w := fun d : Data => beforeInput (code d.q d.r d.i) d.x)
    (r := fun d => List.ofFn d.y) (Writes.input source)
  obtain ⟨hw, hx⟩ := read_frame (w := fun d : Data => code d.q d.r d.i)
    (r := fun d => List.ofFn d.x) inp
  obtain ⟨hq, tail⟩ := read_frame (w := fun d : Data => d.q.val)
    (r := fun d => frame (List.ofFn d.r) (List.replicate d.i.val true)) hw
  obtain ⟨hk, hi⟩ := read_frame (w := fun d : Data => List.ofFn d.r)
    (r := fun d => List.replicate d.i.val true) tail
  have width : Counts source Data.k := hk.length.same fun _ => List.length_ofFn
  have x := prefix_writer width (fun d => (bounds d.q d.r d.i).1) (fun d => d.x) hx
  have y := prefix_writer width (fun d => (bounds d.q d.r d.i).1) (fun d => d.y) hy
  have sx := SATPorts.padded_writer hq _ x (fun d => d.q.property)
  have sy := SATPorts.padded_writer hq _ y (fun d => d.q.property)
  have a := offset_timed width _ _ hk y
  have b := offset_timed width _ _ hk x
  exact (sx.and (Tests.digit x (fun d => d.i) hi)).and
    (sy.and (earlier_timed width _ _ a b)).not

/-- Uniformity is only needed on the framed inputs. The clocked
machine itself defines the language on all other strings. -/
theorem language : ∃ L, InSigmaTwo L ∧ ∀ k (q : BoundedWord k) (r : Transcript k) (i : Fin k),
    L (code q r i) ↔ bit q.val r i := by
  obtain ⟨V, hV⟩ := machine
  let p : Polynomial Nat := Polynomial.X
  let L (w : List Bool) := ∃ x : Transcript (p.eval w.length), ∀ y : Transcript (p.eval w.length),
    (V.generate (beforeInput (beforeInput w x) y)).headD false = true
  refine ⟨L, UniformTwo.compile V p p (fun _ => Iff.rfl), ?_⟩
  intro k q r i
  let h := (bounds q r i).1
  have eq (x y : Transcript (p.eval (code q r i).length)) :
      (V.generate (beforeInput (beforeInput (code q r i) x) y)).headD false =
        test q.val r i (padCoinPrefix h x) (padCoinPrefix h y) :=
    congrArg (fun w : List Bool => w.headD false) (hV ⟨k, q, r, i, x, y⟩)
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨padCoinPrefix h x, fun y => ?_⟩
    obtain ⟨t, rfl⟩ := prefix_onto h y
    exact (eq x t).symm.trans (hx t)
  · rintro ⟨x, hx⟩
    obtain ⟨t, rfl⟩ := prefix_onto h x
    exact ⟨t, fun y => (eq t y).trans (hx _)⟩

end
end NPOracle.H2Closure.FirstAssignment
