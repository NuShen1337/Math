import Statement.Bounds.Anchors.SignData
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! # A product formula for the exponential moment of a sign word -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b : ℝ}

variable {L χ : ℕ} {u α : ℝ}

theorem correlation_swap (x y : Word L) : correlation x y = correlation y x := by
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem sum_exp_sign (u : ℝ) (i : Bool) :
    (∑ j, Real.exp (u*(sign i * sign j))) = 2*Real.cosh u := by
  rw [Fintype.sum_bool,Real.cosh_eq]
  cases i <;> simp [sign] <;> ring

theorem sign_moment (u : ℝ) (x : Word L) :
    (∑ y : Word L, Real.exp (u * correlation x y)) = (2 * Real.cosh u)^L := by
  let f : Fin L → Bool → ℝ := fun i z => Real.exp (u*(sign (x i)*sign z))
  have he := Fintype.prod_sum (κ := fun _ : Fin L => Bool) f
  have h (i : Fin L) : (∑ j, f i j) = 2*Real.cosh u := sum_exp_sign u (x i)
  simp only [h,prod_const,card_univ,Fintype.card_fin] at he
  simp only [correlation,Finset.mul_sum,Real.exp_sum]
  exact he.symm

theorem moment_bound (u : ℝ) (x : Word L) :
    (∑ y : Word L, Real.exp (u * correlation x y)) ≤
      (Fintype.card (Word L):ℝ) * Real.exp (L*(u^2/2)) := by
  rw [sign_moment,Real.exp_nat_mul]
  have hh : (Fintype.card (Word L):ℝ) = 2^L := by simp [Word]
  rw [hh,← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (Real.cosh_pos _).le)
    (mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq _) (by norm_num)) _

end BoundaryDomains.Bounds.Anchor
