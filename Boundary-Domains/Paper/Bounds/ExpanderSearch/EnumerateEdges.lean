import Theoretical.Bounds.ExpanderSearch.CheckExpansion
import Paper.Bounds.Sparse.FiniteExpander

/-! # Choosing the graph by finite enumeration -/

noncomputable section
namespace BoundaryDomains.Bounds.Expanders

open Finset

theorem searchEdges_spec (a : ℕ) :
    (∀ e ∈ searchEdges a, e.1 < e.2) ∧ Expansion univ (searchEdges a) (1/10) 20 := by
  obtain ⟨T,ht⟩ := internal_graph (Fin a)
  have h : ((candidates a).find? checkEdges).isSome = true :=
    List.find?_isSome.mpr ⟨T,candidate_mem ht.1,(checkEdges_iff T).mpr ht⟩
  obtain ⟨E,hE⟩ := Option.isSome_iff_exists.mp h
  rw [searchEdges,hE,Option.getD_some]
  exact (checkEdges_iff E).mp (List.find?_some hE)

end BoundaryDomains.Bounds.Expanders
