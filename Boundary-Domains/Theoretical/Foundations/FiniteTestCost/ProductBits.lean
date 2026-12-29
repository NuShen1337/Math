import Statement.Foundations.FiniteTestCost.InputDigits

/-! # Intermediate signed arithmetic inside a Gaussian multiplication -/

noncomputable section
namespace BoundaryDomains.FiniteVerify

open Matrix Effective Finset FiniteTest
variable {A B : Type}
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem internal_multiplication {a b c d : ℤ} {L : ℕ} (ha : |a| ≤ 2^L) (hb : |b| ≤ 2^L)
    (hc : |c| ≤ 2^L) (hd : |d| ≤ 2^L) :
    |a*b| ≤ 2^(2*L) ∧ |c*d| ≤ 2^(2*L) ∧
    |a*b+c*d| ≤ 2^(2*L+1) ∧ |a*b-c*d| ≤ 2^(2*L+1) := by
  have h {u v : ℤ} (hu : |u| ≤ 2^L) (hv : |v| ≤ 2^L) : |u*v| ≤ 2^(2*L) := by
    rw [abs_mul,two_mul,pow_add]
    exact mul_le_mul hu hv (abs_nonneg _) (by positivity)
  have he := h ha hb
  have hf := h hc hd
  refine ⟨he,hf,?_,?_⟩
  · rw [pow_succ']
    exact (abs_add_le _ _).trans (by omega)
  · rw [pow_succ']
    exact (abs_sub _ _).trans (by omega)

end BoundaryDomains.FiniteVerify
