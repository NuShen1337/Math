import Paper.EmptyIndependentClockModel
import Paper.EmptyIndependent
import Theoretical.Rank.RankProgramNP
import Theoretical.Machines.BitOracle.BitDigits
import Theoretical.Machines.BitOracle.BitWriterIterate

namespace NPOracle.EmptyIndependent
open BitEmit TodaExistential.Timed

variable {A : Type} {s : A → List Bool} {n m : A → Nat}
  {H : ∀ a, Graph (n a)} {x : ∀ a, Transcript (m a)}

theorem support_count (hm : Counts s m) (hx : Writes s (fun a => List.ofFn (x a))) :
    Counts s (fun a => (support (x a)).card) := by
  have d := Tests.digit (f := fun z : Rows m => x z.1) (hx.row m)
    (fun z => z.2) (Counts.column s m)
  refine (hm.filter x d).same fun a => ?_
  simp [support]

theorem independent_test (hn : Counts s n) (hm : Counts s m)
    (hh : Writes s (fun a => List.ofFn (matrix (H a))))
    (hx : Writes s (fun a => List.ofFn (x a)))
    (f : ∀ a, Fin (m a) → Fin (n a))
    (hf : Counts (rowInput s m) (fun z => (f z.1 z.2).val)) :
    Tests s (fun a => independent (fun i j => H a (f a i) (f a j)) (support (x a))) := by
  let r := fun z : Rows m => m z.1
  let b := fun a i j => !(x a i && x a j && H a (f a i) (f a j))
  have d := Tests.digit (f := fun z : Rows m => x z.1) (hx.row m)
    (fun z => z.2) (Counts.column s m)
  have e := Tests.digit (f := fun z : Rows r => x z.1.1) ((hx.row m).row r)
    (fun z => z.2) (Counts.column _ r)
  have hf' := hf.pull (fun z : Rows r => (⟨z.1.1,z.2⟩ : Rows m)) (by
    unfold rowInput
    exact (Counts.column _ r).unary.append (((Writes.input s).row m).row r))
  have edge := Tests.digit (f := fun z : Rows r => matrix (H z.1.1))
    ((hh.row m).row r) (fun z => finProdFinEquiv (f z.1.1 z.1.2, f z.1.1 z.2))
    (hf'.add (((hn.row m).row r).mul (hf.row r)))
  have pair : Tests (rowInput (rowInput s m) r) (fun z => b z.1.1 z.1.2 z.2) := by
    refine (((Tests.and (Writes.row d r) e).and edge).not).same fun z => ?_
    simp [matrix,b]
  have row := Tests.every (hm.row m) (fun z => b z.1 z.2) pair
  refine (Tests.every hm (fun a i => decide (∀ j, b a i j = true)) row).same
    fun a => Bool.eq_iff_iff.mpr ?_
  simp [independent, support, b]
  constructor
  · intro h i hi j hj
    simpa [hi,hj] using h i j
  · intro h i j
    cases hi : x a i
    · exact Or.inl (Or.inl rfl)
    cases hj : x a j
    · exact Or.inl (Or.inr rfl)
    exact Or.inr (h i hi j hj)

theorem output_test {y : ∀ a, Transcript (n a * 2)}
    (hn : Counts s n) (hh : Writes s (fun a => List.ofFn (matrix (H a))))
    (hy : Writes s (fun a => List.ofFn (y a))) :
    Tests s (fun a => output (H a) (y a)) := by
  have hm := hn.mul (Counts.constant s 2)
  have valid := independent_test (H := H) (x := y) hn hm hh hy (fun _ => origin)
    ((Counts.column s (fun a => n a * 2)).div (Counts.constant _ 2))
  have size := support_count (x := y) hm hy
  refine (valid.and ((size.mod (Counts.constant _ 2)).equal (Counts.constant _ 1))).same
    fun a => ?_
  apply Bool.eq_iff_iff.mpr
  simp [output]
  exact fun _ => rfl

theorem threshold_np :
    ∃ O, InNP O ∧ ∀ a : Instance, O (encode a) ↔
      RankAtLeast (empty (a.size * 2)) (output a.graph) (topSystem _) a.threshold := by
  have src : Writes encode (fun a => ThresholdEncoding.unary a.size ++
      (ThresholdEncoding.unary a.threshold ++ List.ofFn (matrix a.graph))) :=
    Writes.input _
  obtain ⟨hn,hr⟩ := src.splitUnary
  obtain ⟨hk,hh⟩ := hr.splitUnary
  let test := fun (a : Instance) (e : Transcript a.size) =>
    independent a.graph (support e) = true ∧ a.threshold ≤ 2 * (support e).card
  have check : ∀ {X : Type} {t : X → List Bool} (u : X → Instance)
      (e : ∀ x, Transcript (u x).size), Writes t (fun x => encode (u x)) →
      Writes t (fun x => List.ofFn (e x)) → Checks t (fun x => test (u x) (e x)) := by
    intro X t u e hu he
    have h := hn.pull u hu
    have valid := independent_test (H := fun i => (u i).graph) (x := e)
      h h (hh.pull u hu) he (fun _ => id) (Counts.column _ _)
    have size := support_count (x := e) h he
    exact valid.isTrue.and (((hk.pull u hu).le ((Counts.constant _ 2).mul size)).check
      fun _ => decide_eq_true_iff)
  obtain ⟨O,np,ok⟩ := RankTruncation.np_on_inputs hn test check
  refine ⟨O,np,fun a => ?_⟩
  rw [ok, threshold]
  constructor
  · exact fun ⟨e,h⟩ => ⟨support e,h⟩
  · rintro ⟨s,hs,hk⟩
    let e : Transcript a.size := fun i => decide (i ∈ s)
    have he : support e = s := by ext; simp [support,e]
    exact ⟨e,by simpa only [test,he] using And.intro hs hk⟩

end NPOracle.EmptyIndependent
