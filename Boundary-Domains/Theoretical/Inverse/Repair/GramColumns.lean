import Theoretical.Inverse.Repair.Synthesis

/-! # The ten off-diagonal terms of the Gram error -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

variable {P : Table Axis d} {V₀ : Forms.Frame (11*d)} {B : Square (11*d)}

theorem sum_other (Y : Axis → Block ℂ n d) (a : ℝ)
    (h : Fits F (fun i j : Axis => i ≠ j) z P)
    (hy : ∀ j, ‖Y j‖ ≤ a) (i : Axis) :
    ‖∑ j ∈ Finset.univ.erase i, Y j * (P j * P i)‖ ≤ 10 * (a*z) := by
  let S := Finset.univ.erase i
  have hc : S.card = 10 := by
    unfold S
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
    rfl
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ S, a*z := by
      apply Finset.sum_le_sum
      intro j hj
      exact (l2_opNorm_mul _ _).trans (mul_le_mul (hy j)
        (h.edge j i (Finset.mem_erase.mp hj).1) (norm_nonneg _) ((norm_nonneg _).trans (hy j)))
    _ = _ := by rw [Finset.sum_const,hc,nsmul_eq_mul]; norm_num

theorem gram_bound (h : Fits F (fun i j : Axis => i ≠ j) z P) (i : Axis) :
    ‖((synth P)ᴴ * synth P - 1) * liftAxis P i‖ ≤ 10 * z := by
  rw [gram_lift h.proj]
  simpa using sum_other _ _ h (lift_contract h.proj) i

theorem annihilate (h : Fits F (fun i j : Axis => i ≠ j) z P)
    (hz : 10*z < 1) (L : Block ℂ n (11*d)) (hl : L * ((synth P)ᴴ * synth P) = 0)
    (i : Axis) : L * liftAxis P i = 0 := by
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image (Finset.univ : Finset Axis)
    (fun j => ‖L * liftAxis P j‖) Finset.univ_nonempty
  have ht := sum_other (fun j => L * liftAxis P j) _ h (fun j => ha j (Finset.mem_univ _)) a
  have he := congrArg (L * ·) (gram_lift h.proj a)
  rw [← Matrix.mul_assoc,Matrix.mul_sub,hl,Matrix.mul_one,zero_sub,Matrix.neg_mul,
    Matrix.mul_sum] at he
  simp only [Matrix.mul_assoc] at he ht
  rw [← he,norm_neg] at ht
  have h0 : ‖L * liftAxis P a‖ ≤ 0 := by
    by_contra! hp
    nlinarith [mul_lt_mul_of_pos_right hz hp]
  exact norm_le_zero_iff.mp ((ha i (Finset.mem_univ _)).trans h0)

end BoundaryDomains.Compiler
