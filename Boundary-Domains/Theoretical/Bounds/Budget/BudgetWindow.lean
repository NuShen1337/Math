import Theoretical.Bounds.Budget.CodeNorm

/-! # Squared energy of the compressed correction -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

open Unitary Module Inertia
variable {J H M R : Square d} {q s w p a b : ℝ}
variable {U : Block ℂ d n} {B : Block ℂ d k}
variable {t L : ℝ} {X Y : Square d}

theorem budget_window {S : Herm d →ₗ[ℝ] Herm n} (hp : 0 < p)
    (hb : ‖S.toContinuousLinearMap‖ ≤ 1/p) (hx : Xᴴ = X)
    (hc : code n (compress U X)+S (code d X) = 0) (he : energy X ≤ (p/2)*d) :
    energy (compress U X) ≤ d/(2*p) := by
  have ht : ‖S (code d X)‖ ≤ (1/p)*‖code d X‖ :=
    (S.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  rw [← norm_code_sq (compress_hermitian _ hx),eq_neg_of_add_eq_zero_left hc,norm_neg]
  refine (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans ?_
  rw [mul_pow,norm_code_sq hx]
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans (le_of_eq ?_)
  field_simp

end BoundaryDomains.Bounds.Budget
