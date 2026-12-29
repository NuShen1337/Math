import Paper.Bounds.Sparse.FiniteExpander

/-! # A concrete supply of sparse partner tests of every size -/

noncomputable section
namespace BoundaryDomains.Bounds.Expanders

open Finset Equiv
open scoped Classical

variable {a b s t n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {α : Type} [LinearOrder α]

theorem on_subset (S : Finset α) :
    ∃ T : Finset (α × α), (∀ e ∈ T, e.1 < e.2) ∧ Expansion S T (1/10) 20 := by
  obtain ⟨T,ht,hx⟩ := internal_graph S
  let f : (S × S) ↪ (α × α) := {
    toFun e := (e.1.val,e.2.val)
    inj' := by
      rintro ⟨x,y⟩ ⟨u,v⟩ h
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h)) }
  refine ⟨T.map f,?_,hx.positive,hx.nonnegative,?_,?_,?_⟩
  · intro e he
    obtain ⟨e,hmem,rfl⟩ := mem_map.mp he
    exact ht e hmem
  · intro e he
    obtain ⟨e,_,rfl⟩ := mem_map.mp he
    exact ⟨e.1.property,e.2.property⟩
  · intro x hx'
    have h := hx.degree ⟨x,hx'⟩ (mem_univ _)
    rw [sum_map]
    convert h using 1
    apply sum_congr rfl
    intro e _
    simp [f,mark,Subtype.ext_iff]
    rfl
  · intro U hu hcard
    let V : Finset S := univ.filter fun x => x.val ∈ U
    have hv (x : S) : x ∈ V ↔ x.val ∈ U := by simp [V]
    have hc : V.card = U.card := by
      refine card_bij' (fun i _ => i.val) (fun i h => ⟨i,hu h⟩)
        (fun i hi => (hv i).mp hi) (fun i hi => (hv _).mpr hi) ?_ ?_ <;> intros <;> rfl
    have h := hx.boundary V (subset_univ _) (by rw [hc,card_univ,Fintype.card_coe]; exact hcard)
    rw [hc] at h
    rw [sum_map]
    convert h using 1
    apply sum_congr rfl
    intro e _
    have hm (x : S) : mark U x.val = mark V x := by
      by_cases he : x.val ∈ U
      · simp [mark,hv,he]
      · simp [mark,hv,he]
    change |mark U e.1.val - mark U e.2.val| = _
    rw [hm,hm]

theorem clusters {k : ℕ} (hk : 2 ≤ k) :
    ∃ T : Fin k → Finset (Fin k × Fin k),
      (∀ i e, e ∈ T i → e.1 < e.2) ∧
      (∀ i, Expansion (partners i) (T i) (1/10) 20) ∧ ClusterTests T 4000 20 := by
  choose T ht hx using (fun i : Fin k => on_subset (partners i))
  refine ⟨T,ht,hx,?_⟩
  have h := cluster_of_expansion hk T hx
  norm_num at h
  exact h

end BoundaryDomains.Bounds.Expanders
