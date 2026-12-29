import Theoretical.Foundations.ClauseGraph.ChoiceRows

/-! # Extending consistent occurrences to a total Boolean assignment -/

noncomputable section
namespace BoundaryDomains.ThreeCNF

open Finset
open scoped Classical

variable {p : Formula} {s : Finset (Fin (p.rows*3))}

theorem read_assignment (hs : (graph p).G.IsIndepSet (↑s : Set (Fin (p.rows*3))))
    (hc : ∀ c : Fin p.rows, ∃ j, place c j ∈ s) : satisfiable p := by
  let a := fun x : List Bool =>
    decide (∃ i ∈ s, (p.entry i).1 = x ∧ (p.entry i).2 = true)
  have h (i : Fin (p.rows*3)) (hi : i ∈ s) :
      a (p.entry i).1 = (p.entry i).2 := by
    cases he : (p.entry i).2 with
    | true => exact decide_eq_true ⟨i,hi,rfl,he⟩
    | false =>
      apply decide_eq_false
      rintro ⟨k,hk,hx,ht⟩
      have hn : (p.entry k).2 ≠ (p.entry i).2 := by simp [ht,he]
      have hi' : k ≠ i := fun h => hn (congrArg (fun j => (p.entry j).2) h)
      exact hs hk hi hi' ((adjacency p _ _).mpr ⟨hi',.inr ⟨hx,hn⟩⟩)
  refine ⟨a,fun c => ?_⟩
  obtain ⟨j,hj⟩ := hc c
  exact ⟨j,h _ hj⟩

theorem clauses_iff (p : Formula) :
    satisfiable p ↔ ∃ s : Finset (Fin (p.rows*3)),
      (graph p).G.IsIndepSet (↑s : Set (Fin (p.rows*3))) ∧ s.card = p.rows := by
  refine ⟨choose_occurrences,?_⟩
  rintro ⟨s,hs,he⟩
  exact read_assignment hs (meets_every_clause hs he.ge)

theorem independence (p : Formula) :
    (graph p).G.indepNum ≤ p.rows ∧
      (satisfiable p ↔ p.rows ≤ (graph p).G.indepNum) := by
  obtain ⟨s,hs⟩ := (graph p).G.exists_isNIndepSet_indepNum
  have hu : (graph p).G.indepNum ≤ p.rows := hs.card_eq.ge.trans (size_bound hs.isIndepSet)
  refine ⟨hu,?_,fun h => (clauses_iff p).mpr ⟨s,hs.isIndepSet,hs.card_eq.trans (le_antisymm hu h)⟩⟩
  intro h
  obtain ⟨t,ht,he⟩ := choose_occurrences h
  exact he.ge.trans ht.card_le_indepNum

end BoundaryDomains.ThreeCNF
