import Theoretical.Foundations.Denominators.MatrixEnergy
import Statement.Foundations.Resources.GridBudget
import Theoretical.Foundations.Denominators.RealBasis
import Theoretical.Bounds.Compression.Minimum

/-! # Entry rounding with the explicit mesh from the paper -/

noncomputable section
namespace BoundaryDomains.GridCost

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d r m n b N : ℕ} {A B : Block ℂ d r} {P Q : Square d}
variable {V : Type*} {E : V → V → Prop} {η z τ : ℝ}

theorem grid_pos (hd : 0 < d) (hη : 0 < η) : 0 < grid d η := by
  exact Nat.ceil_pos.mpr (by positivity)

theorem integral_field (W : Block ℤ d r) : Entries .rational (integral W) := by
  intro i j
  exact ⟨(W i j:ℚ),by simp [integral]⟩

theorem entry_error (h : Entries .real A) (N : ℕ) (i : Fin d) (j : Fin r) :
    ‖((N:ℂ) • A - integral (rounded N A)) i j‖ ≤ 1/2 := by
  have ht : ((A i j).re:ℂ) = A i j := Complex.ext rfl (by simp [show (A i j).im = 0 from h i j])
  have he : ((N:ℂ) • A - integral (rounded N A)) i j =
      (((N:ℝ)*(A i j).re - (round ((N:ℝ)*(A i j).re):ℝ):ℝ):ℂ) := by
    simp only [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_natCast,ht,
      Complex.ofReal_intCast,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,integral,
      Matrix.map_apply,rounded,Matrix.of_apply,Int.coe_castRingHom]
  rw [he,Complex.norm_real,Real.norm_eq_abs]
  exact abs_sub_round _

theorem grid_error (hr : r ≤ d) (h : Entries .real A) (hd : 0 < d) (hη : 0 < η) :
    ‖A-(grid d η:ℂ)⁻¹ • integral (rounded (grid d η) A)‖ ≤ η/16 := by
  let N := grid d η
  have hn : 0 < N := grid_pos hd hη
  have ht : 8*(d:ℝ) ≤ N*η := (div_le_iff₀ hη).mp (Nat.le_ceil _)
  have hs := half_grid_bound hr (entry_error h N)
  have he : A-(N:ℂ)⁻¹ • integral (rounded N A) =
      (N:ℂ)⁻¹ • ((N:ℂ) • A-integral (rounded N A)) := by
    rw [smul_sub,inv_smul_smul₀ (by positivity : (N:ℂ) ≠ 0)]
  change ‖A-(N:ℂ)⁻¹ • integral (rounded N A)‖ ≤ _
  rw [he,norm_smul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ (by positivity : 0 < (N:ℝ))]
  linarith

theorem rounded_size (hr : r ≤ d) (h : Entries .real A) (ha : Aᴴ*A=1)
    (hd : 0 < d) (hη : 0 < η) (ht : η ≤ 1) :
    ‖integral (rounded (grid d η) A)‖ ≤ 2*(grid d η:ℝ) := by
  have hn := grid_pos hd hη
  have hh := norm_sub_le A (A-(grid d η:ℂ)⁻¹ • integral (rounded (grid d η) A))
  rw [sub_sub_cancel,norm_smul,norm_inv,Complex.norm_natCast,
    inv_mul_le_iff₀ (by positivity : 0 < (grid d η:ℝ))] at hh
  rw [mul_comm (2:ℝ)]
  exact hh.trans (mul_le_mul_of_nonneg_left
    (by linarith [Bounds.ortho_norm ha,grid_error hr h hd hη]) (Nat.cast_nonneg _))

end BoundaryDomains.GridCost
