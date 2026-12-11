import Paper.ProjectionAffine
import Paper.ProjectionBucket
import Theoretical.Rank.RankProgramNP

namespace NPOracle.ProjectionBucket

open BitEmit AdaptiveSATBlocks Complexity.PairwiseIndependentHash TodaExistential.Timed

variable {n l k m : Nat}

def evidence (R : Transcript n → Transcript l → Prop)
    (seed : Transcript (affineSeedWidth (k*n) m)) (e : Transcript (k*n+k*l)) :=
  let z := readPair (m := k*n) (n := k*l) e
  affineEval seed z.1 = (fun _ => false) ∧ ∀ i : Fin k, R (readTable z.1 i) (readTable z.2 i)

theorem evidence_iff (R : Transcript n → Transcript l → Prop)
    (seed : Transcript (affineSeedWidth (k*n) m)) :
    (∃ e, evidence (k := k) R seed e) ↔
    ((power (projected R) k).filter fun x => affineEval seed x = fun _ => false).Nonempty := by
  rw [zeroBucket_nonempty_iff R (affineEval seed)]
  constructor
  · rintro ⟨e,zero,valid⟩
    let z := readPair (m := k*n) (n := k*l) e
    refine ⟨blocks k n z.1,blocks k l z.2,valid,?_⟩
    rw [Equiv.symm_apply_apply]
    exact zero
  · rintro ⟨x,y,h,zero⟩
    let a := (blocks k n).symm x
    let b := (blocks k l).symm y
    have eq : readPair (m := k*n) (n := k*l) (Fin.addCases a b) = (a,b) := by simp [readPair]
    refine ⟨Fin.addCases a b,?_⟩
    simp only [evidence,eq]
    refine ⟨zero,fun i => ?_⟩
    change R (blocks k n a i) (blocks k l b i)
    simp only [a,b,Equiv.apply_symm_apply,h]

/-- One NP language serves all powers and bucket widths. Its certificate
contains the projected points and a separate proof row for each point. -/
theorem bucket_np {A : Type} {s : A → List Bool} {d w r j : A → Nat}
    (hd : Counts s d) (hw : Counts s w) (hr : Counts s r) (hj : Counts s j)
    (R : ∀ a, Transcript (d a) → Transcript (w a) → Prop)
    (seed : ∀ a, Transcript (affineSeedWidth (r a*d a) (j a)))
    (hs : Writes s (fun a => List.ofFn (seed a)))
    (check : ∀ {X : Type} {t : X → List Bool} (u : X → A)
      (x : ∀ i, Transcript (d (u i))) (y : ∀ i, Transcript (w (u i))),
      Writes t (fun i => s (u i)) → Writes t (fun i => List.ofFn (x i)) →
      Writes t (fun i => List.ofFn (y i)) → Checks t (fun i => R (u i) (x i) (y i))) :
    ∃ O, InNP O ∧ ∀ a, O (s a) ↔ ((power (projected (R a)) (r a)).filter
      fun x => affineEval (seed a) x = fun _ => false).Nonempty := by
  have size := (hr.mul hd).add (hr.mul hw)
  suffices H : ∃ O, InNP O ∧ ∀ a, O (s a) ↔ ∃ e, evidence (k := r a) (R a) (seed a) e by
    obtain ⟨O,np,h⟩ := H
    exact ⟨O,np,fun a => (h a).trans (evidence_iff _ _)⟩
  apply RankTruncation.np_on_inputs size
  intro X t u e src he
  let k := fun i => r (u i)
  let z := fun i => readPair (m := k i*d (u i)) (n := k i*w (u i)) (e i)
  have len := (hr.mul hd).pull u src
  obtain ⟨hx,hy⟩ := Writes.blocks (n := fun i => k i*w (u i)) (bits := e) len he
  have hash := affine_zero (seed := fun i => seed (u i)) (x := fun i => (z i).1)
    len (hj.pull u src) (hs.pull u src) hx
  have col := Counts.column t k
  have x := Writes.subrow (m := fun a : Rows k => k a.1) ((hd.pull u src).row k)
    (bits := fun a => (z a.1).1) (hx.row k) (fun a => a.2) col
  have y := Writes.subrow (m := fun a : Rows k => k a.1) ((hw.pull u src).row k)
    (bits := fun a => (z a.1).2) (hy.row k) (fun a => a.2) col
  have one := check (fun a : Rows k => u a.1) (fun a => readTable (z a.1).1 a.2)
    (fun a => readTable (z a.1).2 a.2) (src.row k) x y
  exact hash.and (Checks.all (hr.pull u src) (fun i a =>
    R (u i) (readTable (z i).1 a) (readTable (z i).2 a)) one)

end NPOracle.ProjectionBucket
