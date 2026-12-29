import Statement.Bounds.Congruence.OrbitData
import Theoretical.Bounds.Density.CompactSO

/-! # Reflections, orthogonal changes of coordinates and normalization -/

noncomputable section
namespace BoundaryDomains.Bounds.Congruence

open Matrix Finset Filter Topology
open scoped Classical Matrix

variable {s p m k : ℕ} {A B : Matrix (Fin s) (Fin s) ℝ}
  {e w x y : Fin s → ℝ} {a b t : ℝ}

theorem mirror_action (x y : Fin s → ℝ) :
    mirror x *ᵥ y = y-((2/(x ⬝ᵥ x))*(x ⬝ᵥ y)) • x := by
  rw [mirror,sub_mulVec,one_mulVec,smul_mulVec,vecMulVec_mulVec]
  congr 1
  ext i
  simp [Pi.smul_apply,mul_assoc,mul_comm]

theorem mirror_symm (x : Fin s → ℝ) : (mirror x)ᵀ = mirror x := by
  simp [mirror,transpose_smul,transpose_vecMulVec]

theorem mirror_sq (x : Fin s → ℝ) : mirror x * mirror x = 1 := by
  apply Matrix.mulVec_injective
  funext y
  rw [← mulVec_mulVec,mirror_action,mirror_action,one_mulVec,dotProduct_sub,dotProduct_smul,
    smul_eq_mul]
  by_cases h : x ⬝ᵥ x = 0
  · simp [h]
  have he : x ⬝ᵥ y-2/(x ⬝ᵥ x)*(x ⬝ᵥ y)*(x ⬝ᵥ x) = -(x ⬝ᵥ y) := by field_simp; ring
  rw [he,mul_neg,neg_smul]
  abel

theorem turn_orthogonal (e w : Fin s → ℝ) : (turn e w)ᵀ*turn e w = 1 := by
  rw [turn,transpose_mul,mirror_symm,mirror_symm,Matrix.mul_assoc,
    ← Matrix.mul_assoc (mirror (e+w)),mirror_sq,one_mul,mirror_sq]

theorem mirror_fixed (h : x ⬝ᵥ y = 0) : mirror x *ᵥ y = y := by
  rw [mirror_action,h,mul_zero,zero_smul,sub_zero]

theorem mirror_reverse (h : x ⬝ᵥ x = 1) : mirror x *ᵥ x = -x := by
  rw [mirror_action,h,div_one,mul_one,two_smul]
  abel

theorem dot_positive (x : Fin s → ℝ) : 0 ≤ x ⬝ᵥ x := by
  exact sum_nonneg fun i _ => mul_self_nonneg _

theorem normal_unit (hx : x ≠ 0) : normal x ⬝ᵥ normal x = 1 := by
  have hp : 0 < x ⬝ᵥ x :=
    lt_of_le_of_ne (dot_positive _) (Ne.symm (mt dotProduct_self_eq_zero.mp hx))
  rw [normal,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,← sq,inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']

theorem normal_switch (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (hne : x ≠ y) :
    mirror (normal (x-y)) *ᵥ x = y := by
  have hn := normal_unit (sub_ne_zero.mpr hne)
  have hp : 0 < (x-y) ⬝ᵥ (x-y) := lt_of_le_of_ne (dot_positive _)
    (Ne.symm (mt dotProduct_self_eq_zero.mp (sub_ne_zero.mpr hne)))
  have he : 2*((x-y) ⬝ᵥ x) = (x-y) ⬝ᵥ (x-y) := by
    rw [dotProduct_sub,sub_dotProduct,sub_dotProduct,hx,hy,dotProduct_comm x y]
    ring
  rw [mirror_action,hn,div_one,normal,smul_dotProduct,smul_eq_mul,smul_smul,
    mul_left_comm (2:ℝ),he,mul_comm _ (Real.sqrt _)⁻¹,← mul_assoc,← sq,inv_pow,
    Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne',one_smul,sub_sub_cancel]

theorem basis_dot (i : Fin s) (y : Fin s → ℝ) : basis i ⬝ᵥ y = y i := by
  simp [basis,single_dotProduct]

theorem basis_unit (i : Fin s) : basis i ⬝ᵥ basis i = 1 := by
  simp [basis]

theorem basis_off {i j : Fin s} (h : i ≠ j) : basis i ⬝ᵥ basis j = 0 := by
  rw [basis_dot,basis,Pi.single_eq_of_ne h]

end BoundaryDomains.Bounds.Congruence
