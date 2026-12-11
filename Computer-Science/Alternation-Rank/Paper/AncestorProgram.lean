import Paper.AncestorProgramModel
import Paper.AncestorClock

namespace NPOracle.RankTruncation

open SignedTree BitEmit

namespace Program

variable (D : Program) (J : Transcript D.q)

theorem ancestor_parent {i : Fin D.q} (hi : D.ancestorMask J i = true)
    (j : Fin i.val) (e : D.graph.pos i j ∨ D.graph.neg i j) :
    D.ancestorMask J ⟨j.val,j.isLt.trans i.isLt⟩ = true := by
  unfold ancestorMask at *
  obtain ⟨k,hk,path⟩ := @of_decide_eq_true _ (Classical.propDecidable _) hi
  exact @decide_eq_true _ (Classical.propDecidable _) ⟨k,hk,path.head ⟨j.isLt,e⟩⟩

theorem project_system (i : Fin D.q) (p : History i) :
    (D.project J).system i p ↔ D.ancestorMask J i = true ∧ D.system i p := by
  simp [system,project]

theorem project_valid (h : D.Valid) : (D.project J).Valid := by
  intro i p q le
  rw [project_system, project_system]
  rintro ⟨hi,hp⟩
  exact ⟨hi,h i p q (fun j => ⟨fun e => (le j).1 ⟨hi,e⟩,
    fun e => (le j).2 ⟨hi,e⟩⟩) hp⟩

theorem project_run (h : D.Valid) (i : Fin D.q) (hi : D.ancestorMask J i = true) :
    run D.system i = run (D.project J).system i := by
  apply Bool.eq_iff_iff.mpr
  rw [run_spec,run_spec,project_system,and_iff_right hi]
  have eq (j : Fin i.val) (e : D.graph.pos i j ∨ D.graph.neg i j) :
      history (run D.system) i j = history (run (D.project J).system) i j :=
    project_run h _ (D.ancestor_parent J hi j e)
  constructor
  · apply h i
    exact fun j => ⟨fun e => (eq j (.inl e)) ▸ id, fun e => (eq j (.inr e)) ▸ id⟩
  · apply h i
    exact fun j => ⟨fun e => (eq j (.inl e)) ▸ id, fun e => (eq j (.inr e)) ▸ id⟩
termination_by i.val
decreasing_by exact j.isLt

theorem project_answer (h : D.Valid) (reads : ∀ v w, (∀ i, J i = true → v i = w i) →
    D.output v = D.output w) : D.answer = (D.project J).answer := by
  apply reads
  intro i hi
  apply D.project_run J h
  unfold ancestorMask
  exact @decide_eq_true _ (Classical.propDecidable _) ⟨i,hi,.refl⟩

end Program

theorem Uniform.project {A : Type} {s : A → List Bool} {D : A → Program} (M : Uniform s D)
    (J : ∀ a, Transcript (D a).q) (w : Writes s (fun a => List.ofFn (J a))) :
    Uniform s (fun a => (D a).project (J a)) := by
  have mask : Writes s (fun a => List.ofFn ((D a).ancestorMask (J a))) :=
    M.ancestor_mask id (Writes.input s) J w
  refine ⟨M.q,M.size,?_,M.output,?_⟩
  · intro X t u i j src hi hj
    have bit := Tests.digit (f := fun x => (D (u x)).ancestorMask (J (u x)))
      (mask.pull u src) i hi
    obtain ⟨p,n⟩ := M.signs u i j src hi hj
    exact ⟨bit.isTrue.and p,bit.isTrue.and n⟩
  · intro X t u i p y src hi hp hy
    have bit := Tests.digit (f := fun x => (D (u x)).ancestorMask (J (u x)))
      (mask.pull u src) i hi
    exact bit.and (M.verify u i p y src hi hp hy)

end NPOracle.RankTruncation
