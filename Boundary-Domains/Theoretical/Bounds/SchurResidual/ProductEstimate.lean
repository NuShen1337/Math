import Theoretical.Bounds.SchurResidual.MagnitudeBudget
import Theoretical.Bounds.SchurResidual.ResidualEquivalent

/-! # The matrix product and its integral threshold multiplier -/

noncomputable section
namespace BoundaryDomains.Bounds.Schur

open Matrix FiniteTest Finset
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator
variable {d b p q n : ℕ} {U V : IntBlock d}

variable {L R : ℕ}

theorem entry_product {A B : Square d}
    (ha : ∀ i j, ‖A i j‖ ≤ (2:ℝ)^L) (hb : ∀ i j, ‖B i j‖ ≤ (2:ℝ)^R) (i j : Fin d) :
    ‖(A*B) i j‖ ≤ (2:ℝ)^(d+L+R) := by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin d, (2:ℝ)^L * 2^R := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [norm_mul]
      exact mul_le_mul (ha i k) (hb k j) (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      have hd : (d:ℝ) ≤ 2^d := by exact_mod_cast (Nat.lt_two_pow_self (n := d)).le
      rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,pow_add,pow_add,mul_assoc]
      exact mul_le_mul_of_nonneg_right hd (by positivity)

theorem scaled_product (hb : b ≤ 2^L) (hq : q ≤ 2^L)
    (hu : ∀ i j, |(U i j).re| ≤ (b:ℤ) ∧ |(U i j).im| ≤ (b:ℤ))
    (hv : ∀ i j, |(V i j).re| ≤ (b:ℤ) ∧ |(V i j).im| ≤ (b:ℤ)) (i j : Fin d) :
    ‖scalarMap ((q:GaussianInt) • (U*V)) i j‖ ≤ (2:ℝ)^operandExp d L := by
  have ha (i j) : ‖scalarMap U i j‖ ≤ (2:ℝ)^(L+1) := entry_bound hb (hu i j)
  have hc (i j) : ‖scalarMap V i j‖ ≤ (2:ℝ)^(L+1) := entry_bound hb (hv i j)
  have hq' : (q:ℝ) ≤ 2^L := by exact_mod_cast hq
  rw [scalarMap_smul,map_natCast,scalarMap_mul,Matrix.smul_apply,norm_smul,Complex.norm_natCast,
    show operandExp d L = L + (d+(L+1)+(L+1)) by unfold operandExp; omega,pow_add]
  exact mul_le_mul hq' (entry_product ha hc i j) (norm_nonneg _) (by positivity)

end BoundaryDomains.Bounds.Schur
