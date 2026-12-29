import Theoretical.Bounds.ExactTests.SupportReduction
import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-! # Affine constraints specified only on the self-adjoint subspace -/

noncomputable section
namespace BoundaryDomains.Bounds.Reduction

open scoped Classical

open Matrix Module
open scoped ComplexOrder MatrixOrder

variable {d q : ℕ} {K : Type} [RCLike K]

theorem extend_affine (f : selfAdjoint (Block K d d) →ᵃ[ℝ] (Fin q → ℝ)) :
    ∃ L : Block K d d →ₗ[ℝ] (Fin q → ℝ),
      ∀ x : selfAdjoint (Block K d d), f x = L x.val + f 0 := by
  obtain ⟨L,hL⟩ := LinearMap.exists_extend
    (p := selfAdjoint.submodule ℝ (Block K d d)) f.linear
  refine ⟨L,fun x => ?_⟩
  have he : L x.val = f.linear x := LinearMap.congr_fun hL x
  rw [he]
  exact congrFun f.decomp x

theorem real_affine_support (f : selfAdjoint (Block ℝ d d) →ᵃ[ℝ] (Fin q → ℝ))
    (A : selfAdjoint (Block ℝ d d)) (ha : A.val.PosSemidef) :
    ∃ B : selfAdjoint (Block ℝ d d), B.val.PosSemidef ∧ f B = f A ∧
      B.val.rank ≤ A.val.rank ∧ B.val.rank * (B.val.rank + 1) ≤ 2*q := by
  obtain ⟨L,hL⟩ := extend_affine f
  obtain ⟨B,hb,he,hr,hq⟩ := real_support L ha
  let Y : selfAdjoint (Block ℝ d d) := ⟨B,hb.isHermitian.isSelfAdjoint⟩
  refine ⟨Y,hb,?_,hr,?_⟩
  · exact (hL Y).trans ((congrArg (· + f 0) he).trans (hL A).symm)
  · simpa only [Y,Module.finrank_pi,Fintype.card_fin] using hq

theorem complex_affine_support (f : selfAdjoint (Square d) →ᵃ[ℝ] (Fin q → ℝ))
    (A : selfAdjoint (Square d)) (ha : A.val.PosSemidef) :
    ∃ B : selfAdjoint (Square d), B.val.PosSemidef ∧ f B = f A ∧
      B.val.rank ≤ A.val.rank ∧ B.val.rank^2 ≤ q := by
  obtain ⟨L,hL⟩ := extend_affine f
  obtain ⟨B,hb,he,hr,hq⟩ := complex_support L ha
  let Y : selfAdjoint (Square d) := ⟨B,hb.isHermitian.isSelfAdjoint⟩
  refine ⟨Y,hb,?_,hr,?_⟩
  · exact (hL Y).trans ((congrArg (· + f 0) he).trans (hL A).symm)
  · simpa only [Y,Module.finrank_pi,Fintype.card_fin] using hq

end BoundaryDomains.Bounds.Reduction
