import Statement.Foundations.TracialGames.TracialStrategies
import Theoretical.Foundations.GamePerfect.MatrixConsistency

/-! # The density of a trace on a finite matrix subalgebra -/

noncomputable section
namespace BoundaryDomains.Effective

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical ComplexOrder ComplexConjugate

open Saturation

variable {m n d k : ℕ} {A : StarSubalgebra ℂ (Square d)} {G : Arena m n}

theorem tracePairing_injective (A : StarSubalgebra ℂ (Square d)) :
    Function.Injective (tracePairing A) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro X h
  have hz : (X.val * X.valᴴ).trace = 0 := DFunLike.congr_fun h (star X)
  rw [trace_mul_comm] at hz
  exact Subtype.ext (trace_conjTranspose_mul_self_eq_zero_iff.mp hz)

theorem tracePairing_surjective (A : StarSubalgebra ℂ (Square d)) :
    Function.Surjective (tracePairing A) := by
  let _ : FiniteDimensional ℂ A :=
    inferInstanceAs (FiniteDimensional ℂ (A.toSubalgebra.toSubmodule))
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ℂ) (V := A)).symm).mp
  exact tracePairing_injective A

theorem FiniteTrace.density (τ : FiniteTrace A) :
    ∃ D : A, IsSelfAdjoint D.val ∧ (∀ X : A, Commute D.val X.val) ∧
      ∀ X : A, (D.val * X.val).trace = τ.value X := by
  obtain ⟨D,hd⟩ := tracePairing_surjective A τ.value
  have h (X : A) : (D.val * X.val).trace = τ.value X := DFunLike.congr_fun hd X
  refine ⟨D,?_,?_,h⟩
  · have he : star D = D := by
      apply tracePairing_injective A
      apply LinearMap.ext
      intro X
      change (D.valᴴ * X.val).trace = (D.val*X.val).trace
      have hx := congrArg star (h (star X))
      change star (D.val * X.valᴴ).trace = _ at hx
      rw [← trace_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose,
        τ.adjoint,star_star,trace_mul_comm] at hx
      exact hx.trans (h X).symm
    exact congrArg Subtype.val he
  · intro X
    have he : D*X = X*D := by
      apply tracePairing_injective A
      apply LinearMap.ext
      intro Y
      change (D.val * X.val * Y.val).trace = (X.val * D.val * Y.val).trace
      have hxy := τ.cyclic X Y
      rw [← h,← h] at hxy
      change (D.val * (X.val*Y.val)).trace = (D.val * (Y.val*X.val)).trace at hxy
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_cycle D.val Y.val] at hxy
      exact hxy
    exact congrArg Subtype.val he

end BoundaryDomains.Effective
