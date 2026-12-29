import Theoretical.Inverse.Paths.Products
import Theoretical.Inverse.Axes.Retained
import Theoretical.Inverse.LocalEstimates.LocalPolar

/-! # Removing the two normalization factors with a uniform constant -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

theorem sqrt_card (S : Finset Axis) : ‖(Real.sqrt S.card:ℂ)‖ ≤ 4 := by
  have hh : S.card ≤ 11 := (Finset.card_le_univ _).trans (by decide)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_le_iff]
  exact ⟨by norm_num,by exact_mod_cast (show S.card ≤ 4^2 by omega)⟩

variable (p : Row V)

theorem Row.undo_scale (X : Table V m) (h : Orthogonal Z) :
    ((Real.sqrt p.ends.card:ℂ) * (Real.sqrt p.path.card:ℂ)) •
      ((p.signCol Z)ᴴ * p.trailCol Z X) = p.value X := by
  have hu : (Real.sqrt p.ends.card:ℂ) ≠ 0 :=
    by exact_mod_cast (factor_pos (Finset.card_pos.mpr p.ends_nonempty)).ne'
  have hv : (Real.sqrt p.path.card:ℂ) ≠ 0 :=
    by exact_mod_cast (factor_pos (Finset.card_pos.mpr p.path_nonempty)).ne'
  rw [p.inner X h,← mul_inv,smul_inv_smul₀ (mul_ne_zero hu hv)]

theorem Row.scale_cost :
    ‖(Real.sqrt p.ends.card:ℂ) * (Real.sqrt p.path.card:ℂ)‖ ≤ 16 := by
  rw [norm_mul]
  apply (mul_le_mul (sqrt_card p.ends) (sqrt_card p.path) (norm_nonneg _) (by norm_num)).trans
  norm_num

theorem Row.scale_read (X : Table V m) (h : Orthogonal Z)
    (hz : 0 ≤ z) (ht : 16*z ≤ t) :
    badCount (p.value X) t ≤ badCount ((p.signCol Z)ᴴ * p.trailCol Z X) z := by
  rw [← p.undo_scale X h]
  exact (badCount_mono _ (mul_nonneg (norm_nonneg _) hz)
    ((mul_le_mul_of_nonneg_right p.scale_cost hz).trans ht)).trans
      (badCount_scalar_le _ _ hz)

theorem Row.scale_near {a : Allowance} (X : Table V m) (h : Orthogonal Z)
    (he : Near a k ((p.signCol Z)ᴴ * p.trailCol Z X) 0) :
    Near a (16*k) (p.value X) 0 := by
  have hh := scalar_cost (l := 16) he (by decide) (by
    rw [Nat.cast_ofNat];exact p.scale_cost : ‖(Real.sqrt p.ends.card:ℂ) *
      (Real.sqrt p.path.card:ℂ)‖ ≤ ((16:ℕ):ℝ))
  rwa [p.undo_scale X h,smul_zero] at hh

end BoundaryDomains.Compiler
