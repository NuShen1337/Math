import Statement.Bounds.KernelPacking.PackingData
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! # Loewner bound on the sum of the edge squares -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

theorem sum_square_bound [Fintype I] (A : I → Square s) (h : ∀ i, ‖A i‖ ≤ r) :
    (0 : Square s) ≤ ∑ i, (A i)ᴴ * A i ∧
    (∑ i, (A i)ᴴ * A i) ≤ ((Fintype.card I : ℝ)*r^2) • (1 : Square s) := by
  refine ⟨sum_nonneg (fun i _ => (posSemidef_conjTranspose_mul_self _).nonneg),?_⟩
  have hb : ∑ i, (A i)ᴴ * A i ≤ ∑ _ : I, r^2 • (1 : Square s) := by
    apply sum_le_sum
    intro i _
    rw [← Algebra.algebraMap_eq_smul_one]
    exact (CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg _)
      (posSemidef_conjTranspose_mul_self (A i)).nonneg).mp (by
        rw [l2_opNorm_conjTranspose_mul_self,← pow_two]
        exact pow_le_pow_left₀ (norm_nonneg _) (h i) 2)
  rw [sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,smul_smul] at hb
  exact hb

theorem total_edges [Fintype V] (G : V → V → Prop) (Z : Cells V b k s)
    (h : ∀ e : Edge G, ∀ i j, ‖cross Z e i j‖ ≤ r) :
    0 ≤ (∑ e : Edge G, ∑ i, ∑ j, (cross Z e i j)ᴴ * cross Z e i j) ∧
    (∑ e : Edge G, ∑ i, ∑ j, (cross Z e i j)ᴴ * cross Z e i j) ≤
      ((Fintype.card (Edge G) : ℝ)*b^2*k^2*r^2) • (1 : Square s) := by
  have he := sum_square_bound (fun p : Edge G × Slot b k × Slot b k =>
    cross Z p.1 p.2.1 p.2.2) (fun p => h _ _ _)
  have hc : (Fintype.card (Edge G × Slot b k × Slot b k) : ℝ) =
      (Fintype.card (Edge G) : ℝ)*b^2*k^2 := by
    simp only [Slot,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    ring
  rw [hc] at he
  simpa only [Fintype.sum_prod_type] using he

end BoundaryDomains.Bounds.Capacity
