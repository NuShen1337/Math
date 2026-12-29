import Statement.Bounds.ComplexInertia.RealCoordinates
import Mathlib.Analysis.CStarAlgebra.Classes

/-! # Real and imaginary parts in a complex span of a real subspace -/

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

theorem real_scalar [IsScalarTower ℝ ℂ Z] (r : ℝ) (z : Z) : (r:ℂ) • z = r • z :=
  IsScalarTower.algebraMap_smul ℂ r z

theorem pair_scalar [IsScalarTower ℝ ℂ Z] (c : ℂ) (x y : Z) :
    c • (x + I • y) = (c.re • x - c.im • y) + I • (c.im • x + c.re • y) := by
  simp only [← real_scalar,smul_add,smul_smul]
  rw [show c*I = (c.re:ℂ)*I - c.im by
    linear_combination I * (re_add_im c).symm + (c.im:ℂ) * I_sq]
  conv_lhs => lhs; rw [← re_add_im c]
  module

theorem pair_unique (hs : ∀ x ∈ S, ∀ y ∈ S, ⟪x,y⟫_ℂ = (⟪x,y⟫_ℝ:ℂ))
    {x y u v : Z} (hx : x ∈ S) (hy : y ∈ S) (hu : u ∈ S) (hv : v ∈ S)
    (he : x + I • y = u + I • v) : x = u ∧ y = v := by
  have h : x-u + I • (y-v) = 0 := by
    rw [smul_sub,show x-u + (I • y - I • v) = (x + I • y) - (u + I • v) by abel,
      he,sub_self]
  have hi := congrArg (fun z => ⟪y-v,z⟫_ℂ) h
  have hw := S.sub_mem hy hv
  change ⟪y-v,x-u + I • (y-v)⟫_ℂ = ⟪y-v,(0:Z)⟫_ℂ at hi
  rw [inner_add_right,inner_smul_right,hs _ hw _ (S.sub_mem hx hu),hs _ hw _ hw,
    inner_zero_right,real_inner_self_eq_norm_sq] at hi
  have hz : ‖y-v‖^2 = 0 := by
    simpa only [Complex.add_im,Complex.ofReal_im,Complex.ofReal_re,Complex.I_mul_im,
      zero_add,Complex.zero_im] using congrArg Complex.im hi
  have hvy : y = v := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))
  subst v
  exact ⟨add_right_cancel he,rfl⟩

end BoundaryDomains.Bounds.Inertia
