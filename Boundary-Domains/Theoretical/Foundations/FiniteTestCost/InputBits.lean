import Statement.Foundations.FiniteTestCost.InputDigits

/-! # Conversion from coordinates of bounded binary length -/

noncomputable section
namespace BoundaryDomains.FiniteVerify

open Matrix Effective Finset FiniteTest
variable {A B : Type}
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {r : ℝ} {b p q : ℕ} {U : Fin n → IntBlock d} {t : ℚ}

theorem digits_entry {x : GaussianInt} {L : ℕ} (hx : |x.re| ≤ (2:ℤ)^L)
    (hy : |x.im| ≤ (2:ℤ)^L) : ‖(x:ℂ)‖ ≤ (2:ℝ)^(L+1) := by
  rw [GaussianInt.toComplex_def]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_intCast,Complex.norm_intCast,pow_succ']
  have hu : |(x.re:ℝ)| ≤ (2:ℝ)^L := by exact_mod_cast hx
  have hv : |(x.im:ℝ)| ≤ (2:ℝ)^L := by exact_mod_cast hy
  linarith

theorem digits_height {L : ℕ} (h : Digits L b p q t U) : Height (2^(L+1)) b p q t U := by
  have he : (2:ℝ) ≤ 2^(L+1) := by
    simpa using pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) (by omega : 1 ≤ L+1)
  have hu : (2:ℝ)^L ≤ 2^(L+1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
  have hv {i : ℕ} (hi : i ≤ 2^L) : (i:ℝ) ≤ 2^(L+1) :=
    (show (i:ℝ) ≤ 2^L by exact_mod_cast hi).trans hu
  exact ⟨he,hv h.vertices,hv h.order,hv h.denominator,hv h.tolerance,hv h.scale,
    (show |(t.num:ℝ)| ≤ 2^L by exact_mod_cast h.numerator).trans hu,hv h.divisor,
    fun i j k => digits_entry (h.entries i j k).1 (h.entries i j k).2⟩

end BoundaryDomains.FiniteVerify
