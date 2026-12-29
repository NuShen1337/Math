import Theoretical.Bounds.Compression.Energy
import Statement.Bounds.LocalMaps.MapData

/-! # Frobenius length of a real rectangular matrix -/

noncomputable section
namespace BoundaryDomains.Bounds.Local

open Finset Real
open scoped Classical

variable {A : Type} [Fintype A] {a b : A} {x y : A → Bool} {S : Finset A}
variable {w p : (A → Bool) → ℝ} {N m k K Δ : ℕ} {u v t : ℝ}
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {V E : Type} [Fintype E] {l r j : E → V}
  {q : Block ℝ k 1} {W : E → Weight A}

open scoped Matrix.Norms.Frobenius

theorem len_frob (X : Block ℝ m k) : len X = ‖X‖ := by
  rw [len,energy_entries,Finset.sum_comm,Matrix.frobenius_norm_def,Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]

theorem len_nonneg (X : Block ℝ m k) : 0 ≤ len X := by
  exact Real.sqrt_nonneg _

theorem len_sq (X : Block ℝ m k) : (len X)^2 = energy X := by
  exact Real.sq_sqrt (energy_nonneg _)

theorem len_mul (X : Block ℝ m k) (Y : Block ℝ k N) : len (X*Y) ≤ len X*len Y := by
  rw [len_frob,len_frob,len_frob]
  exact Matrix.frobenius_norm_mul _ _

theorem len_scale (a : ℝ) (X : Block ℝ m k) : len (a • X) = |a| * len X := by
  rw [len_frob,len_frob,norm_smul,Real.norm_eq_abs]

theorem len_sub (X Y : Block ℝ m k) : |len X - len Y| ≤ len (X-Y) := by
  simp only [len_frob]
  exact abs_norm_sub_norm_le _ _

theorem len_tri (X Y Z : Block ℝ m k) : len (X-Y) ≤ len (X-Z)+len (Y-Z) := by
  simp only [len_frob,← dist_eq_norm]
  rw [dist_comm Y Z]
  exact dist_triangle _ _ _

theorem len_unit (hq : energy q = 1) : len q = 1 := by
  rw [len,hq,Real.sqrt_one]

theorem len_loss (X : Block ℝ m k) : (len X-1)^2 ≤ (energy X-1)^2 := by
  rw [← len_sq,show (len X)^2 - 1 = (len X-1)*(len X+1) by ring,mul_pow]
  exact le_mul_of_one_le_right (sq_nonneg _) (by nlinarith [len_nonneg X])

end BoundaryDomains.Bounds.Local
