import Statement.Bounds.ExpanderSearch.SearchData

/-! # Integer cut tests characterize the real expansion bounds -/

noncomputable section
namespace BoundaryDomains.Bounds.Expanders

open Finset

variable {a : ℕ}

theorem bit_cast (U : Finset (Fin a)) (i : Fin a) : (bit U i : ℝ) = mark U i := by
  by_cases h : i ∈ U <;> simp [bit,mark,h]

theorem exits_cast (U : Finset (Fin a)) (e : Fin a × Fin a) :
    (exits U e : ℝ) = |mark U e.1 - mark U e.2| := by
  by_cases h : e.1 ∈ U <;> by_cases g : e.2 ∈ U <;> norm_num [exits,mark,h,g]

theorem checkEdges_iff (T : Finset (Fin a × Fin a)) :
    checkEdges T = true ↔ (∀ e ∈ T, e.1 < e.2) ∧ Expansion univ T (1/10) 20 := by
  rw [checkEdges,decide_eq_true_eq]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨hd,hb⟩
    refine ⟨by norm_num,by norm_num,fun _ _ => ⟨mem_univ _,mem_univ _⟩,?_,?_⟩
    · intro i _
      simp_rw [← bit_cast]
      exact_mod_cast hd i
    · intro U hu hl
      rw [card_univ,Fintype.card_fin] at hl
      have h : (U.card:ℝ) ≤ 10 * ∑ e ∈ T, (exits U e : ℝ) := by
        exact_mod_cast hb U (mem_powerset.mpr hu) hl
      simp_rw [exits_cast] at h
      linarith
  · intro h
    constructor
    · intro i
      have hd := h.degree i (mem_univ _)
      simp_rw [← bit_cast] at hd
      exact_mod_cast hd
    · intro U hu hl
      have hb := h.boundary U (mem_powerset.mp hu) (by simpa using hl)
      simp_rw [← exits_cast] at hb
      have h' : (U.card:ℝ) ≤ 10 * ∑ e ∈ T, (exits U e : ℝ) := by linarith
      exact_mod_cast h'

theorem candidate_mem {T : Finset (Fin a × Fin a)} (h : ∀ e ∈ T, e.1 < e.2) :
    T ∈ candidates a := by
  let L := (possibleEdges a).filter fun e => decide (e ∈ T)
  refine List.mem_map.mpr ⟨L,List.mem_sublists.mpr List.filter_sublist,?_⟩
  ext e
  rw [List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
  refine and_iff_right_of_imp fun he => ?_
  rw [possibleEdges,List.mem_filter,decide_eq_true_eq]
  exact ⟨List.mem_flatMap.mpr ⟨e.1,List.mem_finRange _,
    List.mem_map.mpr ⟨e.2,List.mem_finRange _,rfl⟩⟩,h e he⟩

end BoundaryDomains.Bounds.Expanders
