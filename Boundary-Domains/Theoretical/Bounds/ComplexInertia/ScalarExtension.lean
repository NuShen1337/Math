import Theoretical.Bounds.ComplexInertia.RealPair

/-! # The complex extension and its adjoint on real target vectors -/

noncomputable section
namespace BoundaryDomains.Bounds.Inertia

open Module LinearMap Complex
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {X Y Z : Type}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
variable [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
variable [InnerProductSpace ℝ Z]
variable {S : Submodule ℝ Z} {A : Z →ₗ[ℝ] Z} {B : Z →ₗ[ℂ] Z}

theorem map_of_real_coordinate [IsScalarTower ℝ ℂ Z] (T : X →ₗ[ℝ] Z) (x : X) :
    extendMap T (WithLp.toLp 2 fun i => (((stdOrthonormalBasis ℝ X).repr x i):ℂ)) =
      T x := by
  let b := stdOrthonormalBasis ℝ X
  have hv := congrArg T (b.sum_repr x)
  rw [map_sum] at hv
  simpa only [extendMap,LinearMap.coe_mk,AddHom.coe_mk,WithLp.ofLp_toLp,
    map_smul,real_scalar,b] using hv

theorem extended_range [IsScalarTower ℝ ℂ Z] (T : X →ₗ[ℝ] Z) (w : Coordinates X) :
    ∃ x y : X, extendMap T w = T x + I • T y := by
  let b := stdOrthonormalBasis ℝ X
  refine ⟨∑ i, (w i).re • b i,∑ i, (w i).im • b i,?_⟩
  simp only [extendMap,LinearMap.coe_mk,AddHom.coe_mk,map_sum,Finset.smul_sum,
    map_smul,← real_scalar,← Finset.sum_add_distrib,smul_smul,← add_smul]
  simp [mul_comm I,b]

variable [FiniteDimensional ℂ Z] [FiniteDimensional ℝ Z]

theorem extended_adjoint (T : X →ₗ[ℝ] Z) (w : Z)
    (hr : ∀ x, ⟪T x,w⟫_ℂ = (⟪T x,w⟫_ℝ:ℂ)) :
    adjoint (extendMap T) w =
      WithLp.toLp 2 fun i => (((stdOrthonormalBasis ℝ X).repr (adjoint T w) i):ℂ) := by
  let b := stdOrthonormalBasis ℝ X
  ext i
  have he : extendMap T (EuclideanSpace.single i 1) = T (b i) := by
    simp [extendMap,b]
  have ht := adjoint_inner_right (extendMap T) (EuclideanSpace.single i 1) w
  rw [EuclideanSpace.inner_single_left,he,hr,← adjoint_inner_right,
    ← b.repr_apply_apply,map_one,one_mul] at ht
  exact ht

end BoundaryDomains.Bounds.Inertia
