import Statement.Inverse.GraphMinimum.FiberRelation

/-! # Bounding a sum over a rectangular array of residuals -/

noncomputable section
namespace BoundaryDomains.Minimum

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W I J K : Type} {d m n k : ℕ} {x y z s t : ℝ}
  {G : V → V → Prop} {H : W → W → Prop}

theorem grid_norm [Fintype V] [Fintype W] (A : V → W → Square d)
    (h : ∀ u v, ‖A u v‖ ≤ z) :
    ‖∑ u, ∑ v, A u v‖ ≤ (Fintype.card V:ℝ)*(Fintype.card W:ℝ)*z := by
  calc
    _ ≤ ∑ _ : V, ∑ _ : W, z := by
      exact (norm_sum_le _ _).trans (sum_le_sum fun u _ =>
        (norm_sum_le _ _).trans (sum_le_sum fun v _ => h u v))
    _ = _ := by simp [mul_assoc]

theorem sum_error [Fintype W] (hz : 0 ≤ z) (P : Table W d)
    (hp : ∀ i, IsProjection (P i)) (he : ∀ i j, i ≠ j → ‖P i*P j‖ ≤ z) :
    ‖(∑ i, P i)*(∑ i, P i)-(∑ i, P i)‖ ≤ (Fintype.card W:ℝ)^2*z := by
  have h (i : W) : P i = ∑ j, if j=i then P i else 0 := by simp
  have ha : ∑ i, P i = ∑ i, ∑ j, if j=i then P i else 0 :=
    sum_congr rfl fun i _ => h i
  rw [Finset.sum_mul]
  conv_lhs => arg 1; rhs; rw [ha]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  rw [sq]
  apply grid_norm
  intro i j
  split
  · subst j
    rw [(hp i).idem,sub_self,norm_zero]
    exact hz
  · rename_i hji
    rw [sub_zero]
    exact he _ _ (Ne.symm hji)

end BoundaryDomains.Minimum
