import Theoretical.Foundations.ClauseGraph.LiteralNumbers
import Mathlib.Combinatorics.SimpleGraph.Clique

/-! # A satisfying assignment chooses one occurrence in each clause -/

noncomputable section
namespace BoundaryDomains.ThreeCNF

open Finset
open scoped Classical

variable {p : Formula} {s : Finset (Fin (p.rows*3))}

theorem at_most_one (hs : (graph p).G.IsIndepSet (↑s : Set (Fin (p.rows*3)))) :
    Set.InjOn clause (↑s : Set (Fin (p.rows*3))) := by
  intro i hi j hj he
  by_contra h
  exact hs hi hj h ((adjacency p i j).mpr ⟨h,.inl he⟩)

theorem size_bound (hs : (graph p).G.IsIndepSet (↑s : Set (Fin (p.rows*3)))) : s.card ≤ p.rows := by
  rw [← card_image_of_injOn (at_most_one hs)]
  exact (card_le_univ _).trans_eq (Fintype.card_fin _)

theorem meets_every_clause (hs : (graph p).G.IsIndepSet (↑s : Set (Fin (p.rows*3)))) (h : p.rows ≤ s.card)
    (c : Fin p.rows) : ∃ j : Fin 3, place c j ∈ s := by
  have he : s.image clause = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn (at_most_one hs),Fintype.card_fin]
    exact le_antisymm (size_bound hs) h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (he.symm ▸ mem_univ c : c ∈ s.image clause)
  obtain ⟨j,hj⟩ := literal_position i
  exact ⟨j,hj.symm ▸ hi⟩

theorem choose_occurrences (h : satisfiable p) :
    ∃ s : Finset (Fin (p.rows*3)), (graph p).G.IsIndepSet (↑s : Set (Fin (p.rows*3))) ∧ s.card = p.rows := by
  obtain ⟨a,ha⟩ := h
  choose j hj using ha
  let f := fun c => place c (j c)
  have hleft : Function.LeftInverse clause f := fun c => clause_place c (j c)
  refine ⟨univ.image f,?_,?_⟩
  · intro i hi k hk hne hadj
    obtain ⟨c,_,rfl⟩ := mem_image.mp hi
    obtain ⟨e,_,rfl⟩ := mem_image.mp hk
    rcases (adjacency p _ _).mp hadj with ⟨_,he|⟨he,hs⟩⟩
    · exact hne (congrArg f ((hleft c).symm.trans (he.trans (hleft e))))
    · exact hs ((hj c).symm.trans ((congrArg a he).trans (hj e)))
  rw [card_image_of_injective _ hleft.injective,card_univ,Fintype.card_fin]

end BoundaryDomains.ThreeCNF
