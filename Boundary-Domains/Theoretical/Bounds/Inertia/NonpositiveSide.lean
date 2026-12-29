import Statement.Bounds.Inertia.InertiaData

/-! # The quadratic form on the orthogonal complement of its positive spectrum -/

noncomputable section
namespace BoundaryDomains.Bounds.Inertia

open Module LinearMap
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {X Y Z : Type}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
variable {p : ℝ} {T : X →ₗ[ℝ] Z} {U : Y →ₗ[ℝ] Z} {H : Z →ₗ[ℝ] Z}

theorem off_positive (hh : H.IsSymmetric) {z : Z} (hz : z ∈ (positive H)ᗮ) :
    inner ℝ (H z) z ≤ 0 := by
  let b := hh.eigenvectorBasis (n := finrank ℝ Z) rfl
  rw [← b.sum_inner_mul_inner (H z) z]
  apply Finset.sum_nonpos
  intro i _
  let a := hh.eigenvalues (n := finrank ℝ Z) rfl i
  have he : H (b i) = a • b i := hh.apply_eigenvectorBasis rfl i
  by_cases ha : 0 < a
  · have hm : b i ∈ positive H := Submodule.subset_span ⟨a,ha,he⟩
    rw [(Submodule.mem_orthogonal _ _).mp hz (b i) hm,mul_zero]
  · rw [hh z (b i),he,real_inner_smul_right,real_inner_comm z (b i),mul_assoc]
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt ha) (mul_self_nonneg _)

theorem symmetric_difference (T : X →ₗ[ℝ] Z) (U : Y →ₗ[ℝ] Z) (p : ℝ) :
    (difference T U p).IsSymmetric := by
  intro x y
  simp only [difference,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.smul_apply,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right]
  rw [← adjoint_inner_left U,← adjoint_inner_right U,
    ← adjoint_inner_left T,← adjoint_inner_right T]

theorem comparison (hp : 0 < p) {z : Z} (hz : z ∈ (positive (difference T U p))ᗮ) :
    ‖adjoint U z‖ ≤ 1/p*‖adjoint T z‖ := by
  have he := off_positive (symmetric_difference T U p) hz
  simp only [difference,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.smul_apply,inner_sub_left,
    real_inner_smul_left] at he
  rw [← adjoint_inner_right U,← adjoint_inner_right T,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at he
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact sub_nonpos.mp he

end BoundaryDomains.Bounds.Inertia
