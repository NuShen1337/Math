import Statement.Inverse.FreeFrame.OrbitData

/-! # Counting all words through the tested degree -/

noncomputable section
namespace BoundaryDomains.Orbit

open Module Short
open scoped InnerProductSpace Classical

variable {V I : Type} {l : ℕ}
variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D]

theorem mem_space (U : Operators V E) (x : E) {w : Wrd V} (h : w.length ≤ l) :
    applyWord U x w ∈ space U x l := by
  apply Submodule.subset_span
  refine ⟨⟨⟨w.length,Nat.lt_succ_of_le h⟩,w.get⟩,?_⟩
  change applyWord U x (List.ofFn w.get) = _
  rw [List.ofFn_get]

theorem base_mem (U : Operators V E) (x : E) (l : ℕ) : x ∈ space U x l :=
  mem_space U x (w := []) (Nat.zero_le _)

variable [Fintype V]

theorem index_count (V : Type) [Fintype V] (l : ℕ) :
    Fintype.card (Index V l) = ∑ a ∈ Finset.range (l+1), (2*Fintype.card V)^a := by
  unfold Index
  rw [Fintype.card_sigma,← Fin.sum_univ_eq_sum_range]
  simp [Letter,mul_comm]

theorem space_finite (U : Operators V E) (x : E) (l : ℕ) :
    FiniteDimensional ℂ (space U x l) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

theorem space_bound (U : Operators V E) (x : E) (l : ℕ) :
    finrank ℂ (space U x l) ≤ ∑ a ∈ Finset.range (l+1), (2*Fintype.card V)^a := by
  rw [← index_count V]
  unfold space
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card]
  exact Fintype.card_range_le _

end BoundaryDomains.Orbit
