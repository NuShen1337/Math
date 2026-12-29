import Theoretical.Inverse.Axes.AxisStack

/-! # Normalization by the square root of the support size -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

theorem factor_pos (hn : 0 < n) : 0 < Real.sqrt n := by
  positivity

theorem factor_le_one (hn : 0 < n) : ‖(Real.sqrt n:ℂ)⁻¹‖ ≤ 1 := by
  rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (factor_pos hn)]
  apply inv_le_one_of_one_le₀
  rw [Real.le_sqrt (by norm_num) (by positivity),one_pow]
  exact_mod_cast hn

theorem normalize_iso (hn : 0 < n) (h : Aᴴ*A = (n:ℂ) • (1 : Square m)) :
    (normalized n A)ᴴ * normalized n A = 1 := by
  have hp : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hr : (Real.sqrt n:ℂ) * (Real.sqrt n:ℂ) = (n:ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg n)
  rw [normalized,conjTranspose_smul,star_inv₀,Complex.star_def,Complex.conj_ofReal,
    Matrix.smul_mul,Matrix.mul_smul,h,smul_smul,← mul_inv,hr,inv_smul_smul₀ hp]

theorem normalize_product (A : Block ℂ d m) (B : Block ℂ d n) (k r : ℕ) :
    (normalized k A)ᴴ * normalized r B =
      ((Real.sqrt k:ℂ)⁻¹ * (Real.sqrt r:ℂ)⁻¹) • (Aᴴ * B) := by
  rw [normalized,normalized,conjTranspose_smul,star_inv₀,Complex.star_def,
    Complex.conj_ofReal,Matrix.smul_mul,Matrix.mul_smul,smul_smul]

theorem unitary_sum (S : Finset Axis) (X : Axis → Square m)
    (h : ∀ i ∈ S, X i ∈ unitary (Square m)) (hz : ∀ i ∉ S, X i = 0) :
    ∑ i, (X i)ᴴ * X i = (S.card:ℂ) • (1 : Square m) := by
  have he (i : Axis) : (X i)ᴴ * X i = if i ∈ S then 1 else 0 := by
    split
    · exact (h i (by assumption)).1
    · rw [hz i (by assumption),Matrix.mul_zero]
  simp only [he,← Finset.sum_filter]
  simp [Nat.cast_smul_eq_nsmul]

theorem normalized_stack (h : Orthogonal Z) (S : Finset Axis) (hs : S.Nonempty)
    (X : Axis → Square m) (hu : ∀ i ∈ S, X i ∈ unitary (Square m))
    (hz : ∀ i ∉ S, X i = 0) :
    (normalized S.card (stack Z X))ᴴ * normalized S.card (stack Z X) = 1 := by
  exact normalize_iso (Finset.card_pos.mpr hs) ((stack_product h X X).trans
    (unitary_sum S X hu hz))

end BoundaryDomains.Compiler
