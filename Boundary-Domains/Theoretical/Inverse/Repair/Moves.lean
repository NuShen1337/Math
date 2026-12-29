import Theoretical.Inverse.Repair.Recovered
import Theoretical.Foundations.Corners.CornerRead

/-! # From movement of the partial isometry to movement of its image projection -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

variable {P : Table Axis d} {V₀ : Forms.Frame (11*d)} {B : Square (11*d)}

theorem lift_distance (hp : ∀ i, IsProjection (P i)) {R : Square (11*d)}
    (hr : ‖R‖ ≤ 1) (hv : synth P - V₀.val = V₀.val * R * ((synth P)ᴴ * synth P - 1))
    (i : Axis) :
    ‖P i - backed P V₀ i‖ ≤ ‖((synth P)ᴴ * synth P - 1) * liftAxis P i‖ := by
  have h0 : ‖(standard d 0)ᴴ‖ ≤ 1 := by
    rw [l2_opNorm_conjTranspose]
    exact frame_contraction ((standard_orthogonal d).iso 0)
  have he : P i - backed P V₀ i =
      (standard d 0)ᴴ * (standard d 0 * P i - V₀.val * liftAxis P i) := by
    rw [Matrix.mul_sub,← Matrix.mul_assoc,(standard_orthogonal d).iso,Matrix.one_mul,backed,
      Matrix.mul_assoc]
  rw [he]
  exact (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) h0).trans
    (lift_move hp hr hv i))

theorem plane_distance {B : Block ℂ d m} (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) :
    ‖plane A - plane B‖ ≤ 2 * ‖A-B‖ := by
  have he : plane A - plane B = (A-B)*Aᴴ + B*(A-B)ᴴ := by
    rw [plane,plane,Matrix.sub_mul,conjTranspose_sub,Matrix.mul_sub,sub_add_sub_cancel]
  have ht : ‖Aᴴ‖ ≤ 1 := by rw [l2_opNorm_conjTranspose];exact ha
  rw [he,two_mul]
  apply (norm_add_le _ _).trans
  refine add_le_add ((l2_opNorm_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _) ht)) ?_
  exact (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hb).trans
    (l2_opNorm_conjTranspose _).le)

theorem corrected_close (h : Fits F (fun i j : Axis => i ≠ j) z P)
    (hu : ∀ i, standard d 0 * backed P V₀ i = V₀.val * liftAxis P i)
    {R : Square (11*d)} (hr : ‖R‖ ≤ 1)
    (hv : synth P - V₀.val = V₀.val * R * ((synth P)ᴴ * synth P - 1))
    (i : Axis) : ‖P i - corrected P V₀ i‖ ≤ 20*z := by
  have he := plane_distance (h.proj i).norm_le_one (backed_bound h.proj hu i)
  have hs : plane (P i) = P i := by rw [plane,(h.proj i).hermitian,(h.proj i).idem]
  rw [hs] at he
  exact he.trans ((mul_le_mul_of_nonneg_left ((lift_distance h.proj hr hv i).trans
    (gram_bound h i)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

end BoundaryDomains.Compiler
