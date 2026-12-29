import Statement.Inverse.ScalarOrientation.FrameChoice
import Theoretical.Inverse.RankIdeal.RankStar

/-! # Entrywise conjugation is an involution preserving the rank ideal -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {D : Tower}

theorem conjugate_mul (A B : D.Rows) :
    conjugateRows (A*B) = conjugateRows A * conjugateRows B := by
  funext i
  simp only [conjugateRows,Pi.mul_apply,conjTranspose_mul,transpose_mul]

theorem conjugate_null {A : D.Rows} (h : D.null A) : D.null (conjugateRows A) := by
  unfold Tower.null at *
  simpa only [conjugateRows,rank_transpose,rank_conjTranspose] using h

theorem conjugation_map (D : Tower) :
    ∃ σ : D.Space →+* D.Space, PreservesStar σ ∧
      (∀ A, σ (D.reduce A) = D.reduce (conjugateRows A)) ∧
      ∀ z, σ (algebraMap ℂ D.Space z) = algebraMap ℂ D.Space (star z) := by
  let g : D.Rows →+* D.Rows :=
    { toFun := conjugateRows
      map_zero' := by funext i; simp [conjugateRows]
      map_one' := by funext i; simp [conjugateRows]
      map_add' := by intro A B; funext i; simp [conjugateRows]
      map_mul' := conjugate_mul }
  let σ : D.Space →+* D.Space :=
    Ideal.Quotient.lift D.ideal (D.reduce.comp g) (fun A ha =>
      (reduce_zero D _).mpr (conjugate_null ha))
  have hg (A : D.Rows) : σ (D.reduce A) = D.reduce (conjugateRows A) := rfl
  refine ⟨σ,?_,hg,?_⟩
  · intro X
    obtain ⟨A,rfl⟩ := reduce_onto D X
    rw [reduce_star,hg,hg,reduce_star]
    rfl
  · intro z
    change σ (D.reduce (algebraMap ℂ D.Rows z)) = D.reduce (algebraMap ℂ D.Rows (star z))
    rw [hg]
    apply congrArg D.reduce
    funext i
    change ((algebraMap ℂ (Square (D.ord i)) z)ᴴ)ᵀ =
      algebraMap ℂ (Square (D.ord i)) (star z)
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
    simp

end BoundaryDomains.RankRing
