import Statement.Foundations.HomInput.NamedRelations

/-! # A change of input and target names keeps the measurement dimension -/

noncomputable section
namespace BoundaryDomains.HomInput

open Effective Flips Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {V W U : Type} {d n k : ℕ} {Y : Graph}

theorem transport [Fintype W] [Fintype U]
    {R : V → V → Prop} {S : W → W → Prop} {T : U → U → Prop}
    (e : U ≃ W) (h : ∀ i j, S (e i) (e j) ↔ T i j) (ha : assignment R S) :
    assignment R T := by
  obtain ⟨d,hd,P,hp,hs,he⟩ := ha
  refine ⟨d,hd,fun x i => P x (e i),fun x _ => hp x _,?_,?_⟩
  · exact fun x => (e.sum_comp (P x)).trans (hs x)
  · exact fun x y hr i j hn => he x y hr _ _ (mt (h i j).mp hn)

theorem target_names [Fintype W] [Fintype U]
    {R : V → V → Prop} {S : W → W → Prop} {T : U → U → Prop}
    (e : U ≃ W) (h : ∀ i j, S (e i) (e j) ↔ T i j) :
    assignment R S ↔ assignment R T := by
  refine ⟨transport e h,transport e.symm ?_⟩
  intro i j
  simpa only [Equiv.apply_symm_apply] using (h (e.symm i) (e.symm j)).symm

theorem source_names [Fintype W] {R : V → V → Prop} {S : W → W → Prop} (e : U ≃ V) :
    assignment R S ↔ assignment (fun x y => R (e x) (e y)) S := by
  constructor
  · rintro ⟨d,hd,P,hp,hs,he⟩
    exact ⟨d,hd,fun i => P (e i),fun i => hp _,fun i => hs _,fun i j => he _ _⟩
  · rintro ⟨d,hd,P,hp,hs,he⟩
    refine ⟨d,hd,fun i => P (e.symm i),fun _ => hp _,fun _ => hs _,?_⟩
    intro x y hr
    apply he
    simpa using hr

end BoundaryDomains.HomInput
