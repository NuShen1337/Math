import Theoretical.Bounds.Inertia.AdjointNorm
import Theoretical.Bounds.Inertia.NonpositiveSide
import Theoretical.Bounds.Inertia.FactorExtension

/-! # An operator-norm bound with a remainder of at most the positive inertia -/

noncomputable section
namespace BoundaryDomains.Bounds.Inertia

open Module LinearMap
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {X Y Z : Type}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
variable {p : ℝ} {T : X →ₗ[ℝ] Z} {U : Y →ₗ[ℝ] Z} {H : Z →ₗ[ℝ] Z}

theorem factor_inertia (T : X →ₗ[ℝ] Z) (U : Y →ₗ[ℝ] Z) (hp : 0 < p) :
    ∃ (B : Y →ₗ[ℝ] X) (R : Y →ₗ[ℝ] Z),
      U = T ∘ₗ B + R ∧ ‖B.toContinuousLinearMap‖ ≤ 1/p ∧
      finrank ℝ (LinearMap.range R) ≤ positiveIndex (difference T U p) := by
  let S := positive (difference T U p)
  let L := Sᗮ.subtype
  have he (z : Sᗮ) : ‖(adjoint U ∘ₗ L) z‖ ≤ 1/p * ‖(adjoint T ∘ₗ L) z‖ :=
    comparison (T := T) (U := U) (z := (z : Z)) hp z.property
  obtain ⟨A,hA,hf⟩ := extend_bound (adjoint T ∘ₗ L) (adjoint U ∘ₗ L) (p := 1/p) (by positivity) he
  refine ⟨adjoint A,U - T ∘ₗ adjoint A,?_,adjoint_bound A (p := 1/p) (by positivity) hA,?_⟩
  · abel
  have hr : LinearMap.range (U - T ∘ₗ adjoint A) ≤ S :=
    remainder_range (T := T) (U := U) (A := A) (S := S) fun z hz => hf ⟨z,hz⟩
  exact Submodule.finrank_mono hr

end BoundaryDomains.Bounds.Inertia
