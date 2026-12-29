import Theoretical.Inverse.Paths.FinalSigns

/-! # The signed cross product counts every term once -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Short Program

variable (p : Row V) (X : Table V m)

theorem Row.ends_product (a : Fin p.terms) :
    (p.signs m (p.out a))ᴴ * p.trail X (p.out a) = signedProduct X (p.word a) := by
  rw [p.signs_at,p.trail_end,sign_product,minus]
  cases parity (p.word a) <;> simp [Reader.flip]

theorem Row.row_product :
    ∑ i, (p.signs m i)ᴴ * p.trail X i = p.value X := by
  calc
    _ = ∑ i ∈ p.ends, (p.signs m i)ᴴ * p.trail X i := by
      refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro a _ ha
      rw [p.signs_off a ha,conjTranspose_zero,Matrix.zero_mul]
    _ = _ := by
      rw [ends,Finset.sum_image p.out_injective.injOn]
      exact Finset.sum_congr rfl fun a _ => p.ends_product X a

theorem Row.unscaled (h : Orthogonal Z) :
    (stack Z (p.signs m))ᴴ * stack Z (p.trail X) = p.value X := by
  rw [stack_product h,p.row_product]

theorem Row.inner (h : Orthogonal Z) :
    (p.signCol Z)ᴴ * p.trailCol Z X =
      ((Real.sqrt p.ends.card:ℂ)⁻¹ * (Real.sqrt p.path.card:ℂ)⁻¹) • p.value X := by
  rw [signCol,trailCol,normalize_product,p.unscaled X h]

theorem Row.scale_bound :
    ‖(Real.sqrt p.ends.card:ℂ)⁻¹ * (Real.sqrt p.path.card:ℂ)⁻¹‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (factor_le_one (Finset.card_pos.mpr p.ends_nonempty))).trans
      (factor_le_one (Finset.card_pos.mpr p.path_nonempty))

end BoundaryDomains.Compiler
