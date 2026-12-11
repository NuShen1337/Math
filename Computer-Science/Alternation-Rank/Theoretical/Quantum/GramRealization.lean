import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Isomorphisms

open scoped BigOperators Matrix MatrixOrder ComplexOrder

namespace NPOracle

/-- Columns of the positive square root realize a positive semidefinite matrix as a Gram. -/
noncomputable def gramColumns {I : Type} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℂ) (i : I) : EuclideanSpace ℂ I :=
  WithLp.toLp 2 fun j => CFC.sqrt M j i

theorem gram_columns {I : Type} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℂ) (hM : M.PosSemidef) : Matrix.gram ℂ (gramColumns M) = M := by
  have hnonneg : 0 ≤ M := Matrix.nonneg_iff_posSemidef.mpr hM
  have hs : (CFC.sqrt M)ᴴ = CFC.sqrt M :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian
  have hprod : (CFC.sqrt M)ᴴ * CFC.sqrt M = M := by
    rw [hs, ← pow_two, CFC.sq_sqrt M]
  calc
    _ = (CFC.sqrt M)ᴴ * CFC.sqrt M := Matrix.ext fun i j =>
      inner_matrix_col_col (CFC.sqrt M) (CFC.sqrt M) i j
    _ = M := hprod

section Isometry

variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private def coordinatesToVectors (v : I → E) : (I → ℂ) →ₗ[ℂ] E where
  toFun c := ∑ i, c i • v i
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' z c := by simp [Finset.smul_sum, smul_smul]

/-- Families with equal Gram matrices in one finite workspace are related by
a linear isometry of the whole workspace, even if their span is proper. -/
theorem exists_isometry_of_equal_gram [FiniteDimensional ℂ E] (x y : I → E)
    (h : Matrix.gram ℂ x = Matrix.gram ℂ y) :
    ∃ U : E →ₗᵢ[ℂ] E, ∀ i, U (x i) = y i := by
  classical
  let X := coordinatesToVectors x
  let Y := coordinatesToVectors y
  have hnorm (c : I → ℂ) : ‖X c‖ = ‖Y c‖ := by
    have hi : inner ℂ (X c) (X c) = inner ℂ (Y c) (Y c) := by
      change inner ℂ (∑ i, c i • x i) (∑ i, c i • x i) =
        inner ℂ (∑ i, c i • y i) (∑ i, c i • y i)
      rw [← Matrix.star_dotProduct_gram_mulVec, ← Matrix.star_dotProduct_gram_mulVec, h]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm.trans
      ((congrArg (RCLike.re : ℂ → ℝ) hi).trans (inner_self_eq_norm_sq (𝕜 := ℂ) _))
  have hk : LinearMap.ker X ≤ LinearMap.ker Y := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    exact norm_eq_zero.mp (by rw [← hnorm c, hc, norm_zero])
  let T := ((LinearMap.ker X).liftQ Y hk).comp X.quotKerEquivRange.symm.toLinearMap
  have hT (c : I → ℂ) : T ⟨X c, LinearMap.mem_range_self X c⟩ = Y c := by
    simp [T]
  let L : LinearMap.range X →ₗᵢ[ℂ] E :=
    { toLinearMap := T
      norm_map' := fun ⟨z, hz⟩ => by
        obtain ⟨c, rfl⟩ := hz
        change ‖T ⟨X c, _⟩‖ = ‖X c‖
        rw [hT, hnorm] }
  refine ⟨L.extend, fun i => ?_⟩
  let c : I → ℂ := Pi.single i 1
  have hx : X c = x i := by simp [X, coordinatesToVectors, c, Pi.single_apply, ite_smul]
  have hy : Y c = y i := by simp [Y, coordinatesToVectors, c, Pi.single_apply, ite_smul]
  rw [← hx]
  have hres := L.extend_apply (⟨X c, LinearMap.mem_range_self X c⟩ : LinearMap.range X)
  change L.extend (X c) = T ⟨X c, _⟩ at hres
  rw [hres, hT, hy]

end Isometry

end NPOracle
