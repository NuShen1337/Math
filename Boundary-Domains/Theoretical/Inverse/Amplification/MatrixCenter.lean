import Theoretical.Inverse.Amplification.MatrixReadings
import Theoretical.Inverse.TraceRange.TraceInterval
import Mathlib.Data.Matrix.Basis

/-! # The center and the full projection trace interval after amplification -/

noncomputable section
namespace BoundaryDomains.Tracial

open scoped Classical

open Matrix

theorem star_matrix_scalar {R : Type} [Ring R] [StarRing R] {K : Type} [Fintype K] (a : R) :
    star (Matrix.scalar K a) = Matrix.scalar K (star a) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [Matrix.scalar_apply]
  · simp [Matrix.scalar_apply,diagonal_apply_ne _ h,
      diagonal_apply_ne _ (Ne.symm h)]

variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ}
  {K : Type} [Fintype K]

theorem FiniteFactor.matrix_scalarStar (F : FiniteFactor τ) (z : ℂ) :
    star (algebraMap ℂ (Matrix K K R) z) = algebraMap ℂ (Matrix K K R) (star z) := by
  change star (Matrix.scalar K (algebraMap ℂ R z)) = Matrix.scalar K (algebraMap ℂ R (star z))
  rw [star_matrix_scalar,F.scalarStar]

theorem FiniteFactor.matrix_center [Nonempty K] (F : FiniteFactor τ)
    (X : Matrix K K R) (h : ∀ Y, X*Y = Y*X) :
    X = algebraMap ℂ (Matrix K K R) (matrixTrace τ K X) := by
  obtain ⟨a,rfl⟩ := Matrix.mem_range_scalar_of_commute_single
    (M := X) (fun _ _ _ => (h _).symm)
  rw [matrixTrace_scalar]
  change Matrix.scalar K a = Matrix.scalar K (algebraMap ℂ R (τ a))
  refine congrArg (Matrix.scalar K) (F.center a ?_)
  intro b
  have he := h (Matrix.scalar K b)
  rw [← map_mul,← map_mul] at he
  obtain ⟨i⟩ := (inferInstance : Nonempty K)
  simpa [Matrix.scalar_apply] using congrArg (fun M : Matrix K K R => M i i) he

theorem FiniteFactor.matrix_traces [Nonempty K] (F : FiniteFactor τ)
    (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    ∃ P : Matrix K K R, star P = P ∧ P*P = P ∧ matrixTrace τ K P = x := by
  obtain ⟨A,hA,hAA,ha⟩ := F.traces x hx hx'
  refine ⟨Matrix.scalar K A,?_,?_,?_⟩
  · rw [star_matrix_scalar,hA]
  · rw [← map_mul,hAA]
  · rw [matrixTrace_scalar,ha]

end BoundaryDomains.Tracial
