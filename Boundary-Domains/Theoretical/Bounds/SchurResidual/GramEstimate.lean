import Theoretical.Bounds.SchurResidual.ProductEstimate

/-! # The squared diagonal and the Gram term in the residual -/

noncomputable section
namespace BoundaryDomains.Bounds.Schur

open Matrix FiniteTest Finset
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator
variable {d b p q n : ℕ} {U V : IntBlock d}

variable {L : ℕ}

theorem scalar_square (hn : n ≤ 2^L) (i j : Fin d) :
    ‖scalarMap ((n:GaussianInt)^2 • (1 : IntBlock d)) i j‖ ≤ (2:ℝ)^(2*L) := by
  rw [scalarMap_smul,scalarMap_one,map_pow,map_natCast,Matrix.smul_apply]
  by_cases h : i = j
  · subst j
    rw [Matrix.one_apply_eq,smul_eq_mul,mul_one,norm_pow,Complex.norm_natCast,mul_comm 2 L,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn) _
  · simp [Matrix.one_apply_ne h]

theorem scalar_gram (P : IntBlock d)
    (hp : ∀ i j, ‖scalarMap P i j‖ ≤ (2:ℝ)^L) (i j : Fin d) :
    ‖scalarMap (Pᴴ * P) i j‖ ≤ (2:ℝ)^(d+2*L) := by
  have hh (i j) : ‖(scalarMap P)ᴴ i j‖ ≤ (2:ℝ)^L := by
    rw [Matrix.conjTranspose_apply,norm_star]
    exact hp j i
  rw [scalarMap_mul,scalarMap_star,two_mul,← add_assoc]
  exact entry_product hh hp i j

theorem residual_entry (P : IntBlock d) (hn : n ≤ 2^(3*L))
    (hp : ∀ i j, ‖scalarMap P i j‖ ≤ (2:ℝ)^operandExp d L) (i j : Fin d) :
    ‖scalarMap (FiniteTest.residual P n) i j‖ ≤ (2:ℝ)^(d+2*operandExp d L+1) := by
  rw [FiniteTest.residual,scalarMap_sub,Matrix.sub_apply,pow_succ (2:ℝ),mul_two]
  refine (norm_sub_le _ _).trans (add_le_add ((scalar_square hn i j).trans ?_)
    (scalar_gram P hp i j))
  exact pow_le_pow_right₀ (by norm_num) (by unfold operandExp; omega)

end BoundaryDomains.Bounds.Schur
