import Theoretical.Bounds.FrameRounding.EntryPerturb

/-! # The rectangular square-root dependence of the frame error -/

noncomputable section
namespace BoundaryDomains.Bounds.FrameCode

open Matrix GridCost
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

variable {d r N : ℕ} {P Q : Square d} {A B : Block ℂ d r} {η : ℝ}

theorem rectangular_error (hB : Entries .real B) (hn : 0 < N)
    (he : ∀ i j, ‖A i j-B i j‖ ≤ 1/(4*(N:ℝ))) :
    ‖A - (N:ℂ)⁻¹ • integral (rounded N B)‖ ≤ 3/(4*(N:ℝ))*Real.sqrt ((d:ℝ)*r) := by
  let U := (N:ℂ) • A - integral (rounded N B)
  have h : ‖U‖^2 ≤ ∑ _j : Fin r, ∑ _i : Fin d, ((3:ℝ)/4)^2 := by
    refine (op_sq_le_entries U).trans (Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun i _ => ?_)
    exact pow_le_pow_left₀ (norm_nonneg _) (ApproximateFrame.rounded_entry hB hn he i j) 2
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have ht : ‖U‖ ≤ 3/4*Real.sqrt ((d:ℝ)*r) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact h.trans_eq (by ring)
  have hx : A - (N:ℂ)⁻¹ • integral (rounded N B) = (N:ℂ)⁻¹ • U := by
    rw [show U = (N:ℂ) • A - integral (rounded N B) from rfl,smul_sub,
      inv_smul_smul₀ (Nat.cast_ne_zero.mpr hn.ne' : (N:ℂ) ≠ 0)]
  rw [hx,norm_smul,norm_inv,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (N:ℝ)⁻¹)).trans_eq ?_
  field_simp

theorem rectangular_scale (hr : r ≤ d) (hn : 0 < N) (hs : 16*(d:ℝ) ≤ N*η) :
    3/(4*(N:ℝ))*Real.sqrt ((d:ℝ)*r) ≤ 3*η/64 := by
  have h : Real.sqrt ((d:ℝ)*r) ≤ d := by
    apply (Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _,?_⟩)
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hr) (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 3/(4*(N:ℝ)))).trans ?_
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

end BoundaryDomains.Bounds.FrameCode
