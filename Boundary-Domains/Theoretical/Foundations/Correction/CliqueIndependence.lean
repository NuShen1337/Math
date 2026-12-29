import Theoretical.Foundations.Packing.ProjectionAngle

/-! # Small overlap makes the sum of ranges direct for a clique of any size -/

noncomputable section
namespace BoundaryDomains.Correction

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {k d n s : ℕ} {I : Type} {F : Coeff} {z : ℝ}

variable [Fintype I] {P : Table I d}

theorem bound_component (hz : 0 ≤ z) (hp : Fits F (fun i j => i ≠ j) z P)
    (x : I → EuclideanSpace ℂ (Fin d))
    (hx : ∀ i, toEuclideanLin (P i) (x i) = x i) (hs : (∑ i, x i) = 0)
    (i : I) : ‖x i‖ ≤ z * ∑ j, ‖x j‖ := by
  have he := congrArg (toEuclideanLin (P i)) hs
  rw [map_sum,map_zero,← sum_erase_add _ _ (mem_univ i),hx,add_eq_zero_iff_eq_neg] at he
  calc
    _ = ‖∑ j ∈ univ.erase i, toEuclideanLin (P i) (x j)‖ := by rw [he,norm_neg]
    _ ≤ ∑ j ∈ univ.erase i, ‖toEuclideanLin (P i) (x j)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ univ.erase i, z * ‖x j‖ := sum_le_sum fun j hj =>
      Cycle.neighbor_norm (hp.edge _ _ (mem_erase.mp hj).1.symm) (hx j)
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun j _ _ => mul_nonneg hz (norm_nonneg _)

theorem direct_sum (hz : 0 ≤ z) (hc : Fintype.card I * z < 1)
    (hp : Fits F (fun i j => i ≠ j) z P) (x : I → EuclideanSpace ℂ (Fin d))
    (hx : ∀ i, toEuclideanLin (P i) (x i) = x i) (hs : (∑ i, x i) = 0) :
    ∀ i, x i = 0 := by
  have ho := sum_le_sum (s := univ) (fun i _ => bound_component hz hp x hx hs i)
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc] at ho
  intro i
  by_contra hn
  have hpos : 0 < ∑ j, ‖x j‖ := (norm_pos_iff.mpr hn).trans_le
    (single_le_sum (f := fun j => ‖x j‖) (fun j _ => norm_nonneg _) (mem_univ i))
  exact (mul_lt_of_lt_one_left hpos hc).not_ge ho

end BoundaryDomains.Correction
