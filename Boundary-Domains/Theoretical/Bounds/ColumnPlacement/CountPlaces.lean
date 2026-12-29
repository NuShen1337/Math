import Statement.Bounds.KernelPacking.PlacedData

/-! # Counting the slots of all row bases -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

theorem count_places [Fintype V] (b : ℕ) (m : V → ℕ) :
    Fintype.card (Places b m) = b * ∑ i, m i := by
  simp [Places,Fintype.card_sigma,Finset.mul_sum]

theorem allocate [Fintype V] {m : V → ℕ} {N : ℕ} (hc : ∑ i, m i = k * N) (s b : ℕ) :
    ∃ T : Finset (Fin s), T.card = min s (b*N) ∧ Nonempty (Allocation k b T m) := by
  obtain ⟨T,_,ht⟩ := Finset.exists_subset_card_eq (s := univ (α := Fin s))
    (n := min s (b*N)) (by simp)
  refine ⟨T,ht,Function.Embedding.nonempty_of_card_le ?_⟩
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,ht,count_places,hc,mul_left_comm b]
  exact Nat.mul_le_mul_left k (min_le_right _ _)

end BoundaryDomains.Bounds.Capacity
