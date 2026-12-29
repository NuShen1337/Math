import Theoretical.Foundations.MagicSquare.MagicParity

/-! # The maximum independent set meets exactly five contexts -/

noncomputable section
namespace BoundaryDomains.Magic

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

theorem different_lines {s : Finset Vertex} (hs : graph.IsIndepSet s) :
    Set.InjOn Prod.fst (s : Set Vertex) := by
  intro u hu v hv he
  exact Classical.byContradiction fun h => hs hu hv h ⟨h,Or.inl he⟩

theorem missed_line {s : Finset Vertex} (hs : graph.IsIndepSet s) :
    s.image Prod.fst ≠ univ := by
  intro he
  have full (c : Context) : ∃ a : Answer, (c,a) ∈ s := by
    obtain ⟨⟨d,a⟩,ha,hd⟩ := mem_image.mp (show c ∈ s.image Prod.fst by rw [he]; exact mem_univ c)
    exact ⟨a,by rwa [← show d = c from hd]⟩
  choose a ha using full
  apply no_consistent_six a
  intro i j
  have hn : (Sum.inl i,a (.inl i)) ≠ (Sum.inr j,a (.inr j)) := by simp
  exact Classical.byContradiction fun h =>
    hs (ha _) (ha _) hn ⟨hn,Or.inr ⟨j,i,rfl,h⟩⟩

theorem bound_five {s : Finset Vertex} (hs : graph.IsIndepSet s) : s.card ≤ 5 := by
  have ht : s.image Prod.fst ⊂ univ := Finset.ssubset_iff_subset_ne.mpr
    ⟨subset_univ _,missed_line hs⟩
  have h := card_lt_card ht
  rw [card_image_of_injOn (different_lines hs),card_univ,
    show Fintype.card Context = 6 by simp [Context]] at h
  exact Nat.le_of_lt_succ h

theorem five_positive : ∃ s : Finset Vertex, graph.IsIndepSet s ∧ s.card = 5 := by
  let p : Context ↪ Vertex := ⟨fun c => (c,false,false),fun _ _ h => congrArg Prod.fst h⟩
  have positive (c : Context) (hc : c ≠ lastColumn) (i : Fin 3) :
      signs c (false,false) i = false := by
    fin_cases i <;> simp [signs,oddLine,hc]
  refine ⟨(univ.erase lastColumn).map p,?_,?_⟩
  · intro u hu v hv h e
    obtain ⟨c,hc,rfl⟩ := mem_map.mp hu
    obtain ⟨d,hd,rfl⟩ := mem_map.mp hv
    rcases e.2 with eq|⟨i,j,_,he⟩
    · exact h (congrArg p eq)
    · exact he ((positive c (mem_erase.mp hc).1 i).trans (positive d (mem_erase.mp hd).1 j).symm)
  · rw [card_map,card_erase_of_mem (mem_univ _),card_univ]
    simp [Context]

theorem independence : graph.indepNum = 5 := by
  obtain ⟨s,hs,he⟩ := five_positive
  obtain ⟨t,ht⟩ := graph.exists_isNIndepSet_indepNum
  exact le_antisymm (ht.2 ▸ bound_five ht.1) (he ▸ hs.card_le_indepNum)

end BoundaryDomains.Magic
