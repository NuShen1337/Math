import Paper.Bounds.SerialBounds.CommonOrder
import Paper.Bounds.SerialBounds.SharedUnitary

/-! # Independent costs in separate coordinates and a failure with shared variables -/

noncomputable section
namespace BoundaryDomains.Bounds.Experiment

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I : Type} [Fintype I]

/-- The index sets for a direct sum and a tensor product, allowing different
orders in each factor. The two minima use only independent choices. -/
theorem separate_orders (D : I → Set ℕ) (hd : ∀ i, (D i).Nonempty) :
    IsLeast {m : ℕ | ∃ d : I → ℕ, (∀ i, d i ∈ D i) ∧
        Fintype.card (Σ i, Fin (d i)) = m} (∑ i, sInf (D i)) ∧
    IsLeast {m : ℕ | ∃ d : I → ℕ, (∀ i, d i ∈ D i) ∧
        Fintype.card (∀ i, Fin (d i)) = m} (∏ i, sInf (D i)) := by
  have hm : ∀ i, sInf (D i) ∈ D i := fun i => Nat.sInf_mem (hd i)
  constructor
  · refine ⟨⟨_,hm,by simp [Fintype.card_sigma]⟩,?_⟩
    rintro m ⟨d,h,rfl⟩
    simp only [Fintype.card_sigma,Fintype.card_fin]
    exact sum_le_sum fun i _ => Nat.sInf_le (h i)
  refine ⟨⟨_,hm,by simp [Fintype.card_pi]⟩,?_⟩
  rintro m ⟨d,h,rfl⟩
  simp only [Fintype.card_pi,Fintype.card_fin]
  exact prod_le_prod fun i _ => Nat.sInf_le (h i)

/-- Separate exact assignments exist in every positive order. Identifying
their variables forces a positive tolerance in that very same order. -/
theorem sharing_cost {d : ℕ} (hd : 0 < d) :
    (∃ U V : Square d, Uᴴ*U = 1 ∧ U*Uᴴ = 1 ∧ Vᴴ*V = 1 ∧ V*Vᴴ = 1 ∧
      max ‖U-1‖ ‖V+1‖ = 0) ∧
    IsLeast {z | ∃ U : Square d, Uᴴ*U = 1 ∧ U*Uᴴ = 1 ∧ max ‖U-1‖ ‖U+1‖ = z}
      (Real.sqrt 2) := by
  exact ⟨⟨1,-1,by simp⟩,opposite_attained hd⟩

end BoundaryDomains.Bounds.Experiment
