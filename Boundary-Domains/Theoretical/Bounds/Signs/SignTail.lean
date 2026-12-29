import Theoretical.Bounds.Signs.SignSum

/-! # Bounding the two tails at once by a finite exponential sum -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b : ℝ}

variable {L χ : ℕ} {u α : ℝ}

theorem weight_nonneg (u : ℝ) (x y : Word L) : 0 ≤ potential u x y := by
  unfold potential
  positivity

theorem weight_bound (u : ℝ) (x : Word L) :
    (∑ y : Word L, potential u x y) ≤
      2 * (Fintype.card (Word L):ℝ) * Real.exp (L*(u^2/2)) := by
  simp only [potential,sum_add_distrib]
  have hne := moment_bound (-u) x
  rw [neg_sq] at hne
  linarith [moment_bound u x]

theorem correlation_small {x y : Word L} (hu : 0 < u)
    (h : potential u x y < Real.exp (L*u^2)) :
    |correlation x y| < (L:ℝ)*u := by
  have h₁ : u * correlation x y < (L:ℝ)*u^2 :=
    Real.exp_lt_exp.mp ((lt_add_of_pos_right _ (Real.exp_pos _)).trans h)
  have h₂ : -u * correlation x y < (L:ℝ)*u^2 :=
    Real.exp_lt_exp.mp ((lt_add_of_pos_left _ (Real.exp_pos _)).trans h)
  rw [abs_lt]
  constructor <;> apply lt_of_mul_lt_mul_left _ hu.le <;> linarith

end BoundaryDomains.Bounds.Anchor
