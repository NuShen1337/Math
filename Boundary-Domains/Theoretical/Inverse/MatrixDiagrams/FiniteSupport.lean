import Statement.Inverse.MatrixDiagrams.FiniteNames

/-! # Evaluation is local to the occurring variables -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem local_eval (T U : Table I d) (f : Expr I) (h : ∀ i ∈ symbols f, T i = U i) :
    eval T f = eval U f := by
  induction f with
  | var i => exact h i (mem_singleton_self _)
  | const _ => rfl
  | adj f hf => rw [eval,eval,hf h]
  | add f g hf hg =>
    rw [eval,eval,hf (fun i hi => h i (mem_union_left _ hi)),
      hg (fun i hi => h i (mem_union_right _ hi))]
  | mul f g hf hg =>
    rw [eval,eval,hf (fun i hi => h i (mem_union_left _ hi)),
      hg (fun i hi => h i (mem_union_right _ hi))]

theorem name_retraction [Fintype J] (L : J → Expr I) (i : I) :
    ∃ (s : Finset I) (p : I → ↥s), ∀ j, ∀ v ∈ symbols (L j), (p v).val = v := by
  let s := symbolsOf L i
  have hi : i ∈ s := mem_insert_self _ _
  refine ⟨s,compressNames s ⟨i,hi⟩,fun j v hv => ?_⟩
  have hm : v ∈ s := mem_insert_of_mem (mem_biUnion.mpr ⟨j,mem_univ _,hv⟩)
  simp [compressNames,hm]

end BoundaryDomains.RankRing
