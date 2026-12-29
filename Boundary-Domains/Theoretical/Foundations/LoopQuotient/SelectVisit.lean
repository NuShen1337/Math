import Theoretical.Foundations.LoopQuotient.CountVisits

/-! # Recovering the first occurrence of a numbered object -/

namespace BoundaryDomains.Bounded

open scoped Classical

variable {q : ℕ → ℕ → Prop} {n i k : ℕ}

theorem firstVisit.label_eq (hf : firstVisit q i) (hi : i < n) :
    labelAt q n (labelCount q i) = i := by
  unfold labelAt
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
  · exact ite_eq_left ⟨hf, rfl⟩
  · intro j _ hji
    exact ite_eq_right (fun h => hji (firstVisit.unique h.1 hf h.2))

theorem labelAt_spec (hk : k < labelCount q n) :
    labelAt q n k < n ∧ firstVisit q (labelAt q n k) ∧
      labelCount q (labelAt q n k) = k := by
  obtain ⟨i,hi,hf,rfl⟩ := firstVisit.exists_index hk
  rw [hf.label_eq hi]
  exact ⟨hi,hf,rfl⟩

end BoundaryDomains.Bounded
