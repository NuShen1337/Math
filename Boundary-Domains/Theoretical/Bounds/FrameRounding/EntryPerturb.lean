import Theoretical.Foundations.Denominators.GridChoice

/-! # Rounding a frame known within one quarter of a grid interval -/

noncomputable section
namespace BoundaryDomains.Bounds.ApproximateFrame

open Matrix Finset GridCost
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d r N : ℕ} {A B : Block ℂ d r} {P : Square d} {h z : ℝ}

theorem rounded_entry (hB : Entries .real B) (hn : 0 < N)
    (he : ∀ i j, ‖A i j-B i j‖ ≤ 1/(4*(N:ℝ))) (i : Fin d) (j : Fin r) :
    ‖((N:ℂ) • A - integral (rounded N B)) i j‖ ≤ 3/4 := by
  have hh : ‖((N:ℂ) • A) i j - ((N:ℂ) • B) i j‖ ≤ 1/4 := by
    rw [Matrix.smul_apply,Matrix.smul_apply,← smul_sub,norm_smul,Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left (he i j) (by positivity : 0 ≤ (N:ℝ))).trans ?_
    field_simp
    norm_num
  rw [Matrix.sub_apply]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (((N:ℂ) • B) i j) _).trans
  have hr := entry_error hB N i j
  rw [Matrix.sub_apply] at hr
  linarith

theorem rounded_frame (hr : r ≤ d) (hB : Entries .real B) (hn : 0 < N)
    (ht : 16*(d:ℝ) ≤ N*h) (he : ∀ i j, ‖A i j-B i j‖ ≤ 1/(4*(N:ℝ))) :
    ‖A-(N:ℂ)⁻¹ • integral (rounded N B)‖ ≤ 3*h/64 := by
  let U := (N:ℂ) • A - integral (rounded N B)
  have hb : ∀ i j, ‖(((2/3:ℂ) • U) i j)‖ ≤ 1/2 := by
    intro i j
    rw [Matrix.smul_apply,norm_smul,norm_div]
    norm_num
    have hu : ‖U i j‖ ≤ 3/4 := rounded_entry hB hn he i j
    linarith
  have hs := half_grid_bound hr hb
  rw [norm_smul,norm_div] at hs
  norm_num at hs
  have hx : A-(N:ℂ)⁻¹ • integral (rounded N B) = (N:ℂ)⁻¹ • U := by
    rw [show U = (N:ℂ) • A - integral (rounded N B) from rfl,smul_sub,
      inv_smul_smul₀ (by positivity : (N:ℂ) ≠ 0)]
  rw [hx,norm_smul,norm_inv,Complex.norm_natCast,
    inv_mul_le_iff₀ (by positivity : 0 < (N:ℝ))]
  linarith

end BoundaryDomains.Bounds.ApproximateFrame
