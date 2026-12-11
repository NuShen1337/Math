import Theoretical.Rank.RankProgramChain
import Theoretical.Hierarchy.Advice.UniformTwoPadded

namespace NPOracle.RankTruncation

open BitEmit AdaptiveSATBlocks

open TodaExistential.Timed RawSATBatch BitOracleTime SATQueryCertificate BinaryResidue

/-- The actual language is defined on all binary strings by a total
machine. It only needs to implement the specified test on the image
of the query generator. -/
theorem np_on_inputs {A : Type} {s : A → List Bool} {k : A → Nat}
    (hk : Counts s k) (test : ∀ a, Transcript (k a) → Prop)
    (ht : ∀ {X : Type} {t : X → List Bool} (u : X → A)
      (e : ∀ x, Transcript (k (u x))), Writes t (fun x => s (u x)) →
      Writes t (fun x => List.ofFn (e x)) → Checks t (fun x => test (u x) (e x))) :
    ∃ O, InNP O ∧ ∀ a, O (s a) ↔ ∃ e, test a e := by
  obtain ⟨p,hp⟩ := hk.bound
  let X := Σ a, Transcript (p.eval (s a).length)
  let src := fun x : X => beforeInput (s x.1) x.2
  obtain ⟨hw,hy⟩ := read_frame (s := src) (w := fun x => s x.1)
    (r := fun x => List.ofFn x.2) (Writes.input src)
  have pre := prefix_writer (hk.pull Sigma.fst hw) (fun x => hp x.1) (fun x => x.2) hy
  have c := ht Sigma.fst _ hw pre
  unfold Checks at c
  obtain ⟨V,hV⟩ := c
  let raw := fun (w : List Bool) (y : Transcript (p.eval w.length)) =>
    (V.generate (beforeInput w y)).headD false
  have hraw := UniformTwo.np_of_tests p raw
    ((Writes.from_function (h := V.generate) ⟨V,rfl⟩ _).head)
  refine ⟨_,hraw,fun a => ?_⟩
  have exactness (y : Transcript (p.eval (s a).length)) :
      raw (s a) y = true ↔ test a (padCoinPrefix (hp a) y) := by
    have run := hV ⟨a,y⟩
    change V.generate (beforeInput (s a) y) =
      [@decide (test a (padCoinPrefix (hp a) y)) (Classical.propDecidable _)] at run
    unfold raw
    rw [run]
    simp
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨_,(exactness y).mp hy⟩
  · rintro ⟨e,he⟩
    obtain ⟨y,rfl⟩ := prefix_onto (hp a) e
    exact ⟨y,(exactness y).mpr he⟩

namespace Uniform

variable {A : Type} {s : A → List Bool} {D : A → Program} (M : Uniform s D)

include M

theorem threshold {r : A → Nat} (hr : Counts s r) (valid : ∀ a, (D a).Valid) :
    ∃ O, InNP O ∧ ∀ a, O (s a) ↔ (D a).reaches (r a) := by
  have count := M.bits id (Writes.input s) hr
  obtain ⟨O,np,hO⟩ := np_on_inputs count (fun a => (D a).accepts (r a))
    (fun u e hw he => M.check u hw (hr.pull u hw) e he)
  exact ⟨O,np,fun a => (hO a).trans ((D a).correct (valid a) _)⟩

/-- All positive thresholds through the sentinel p+1 use one language.
The unary row index is the only added input. -/
theorem batch {p : A → Nat} (valid : ∀ a, (D a).Valid) :
    ∃ O, InNP O ∧ ∀ a (i : Fin (p a+1)),
      O (ThresholdEncoding.unary i.val ++ s a) ↔ (D a).reaches (i.val+1) := by
  let k := fun a => p a + 1
  let t := rowInput s k
  have h := (Counts.column s k).add (Counts.constant _ 1)
  have hw := (Writes.input s).row k
  have count := M.bits Sigma.fst hw h
  obtain ⟨O,np,hO⟩ := np_on_inputs count (fun a : Rows k => (D a.1).accepts (a.2.val+1))
    (fun u e src he => M.check (fun x => (u x).1) (hw.pull u src) (h.pull u src) e he)
  exact ⟨O,np,fun a i => (hO ⟨a,i⟩).trans ((D a).correct (valid a) _)⟩

end Uniform

end NPOracle.RankTruncation
