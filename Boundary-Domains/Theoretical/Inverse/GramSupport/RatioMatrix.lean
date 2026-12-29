import Theoretical.Inverse.GramSupport.RatioEigenvalues
import Theoretical.Inverse.NumberField.PolynomialGram

/-! # Rational functional calculus kills the entire kernel -/

noncomputable section
namespace BoundaryDomains.Factor

open Matrix Polynomial Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder ComplexConjugate Classical

variable {F : Coeff} {d : ℕ} {A M : Square d} {f : Fin 4 → ℚ[X]} {t : ℝ}

theorem ratio_identity (h : M.IsHermitian) (g : ℚ[X])
    (hg : ∀ i, aeval (h.eigenvalues i) g = (1-h.eigenvalues i)/h.eigenvalues i) :
    aeval M g = gramRatio h := by
  let D := diagonal (fun i => (h.eigenvalues i : ℂ))
  let e := (Unitary.conjStarAlgAut ℂ (Square d) h.eigenvectorUnitary).toAlgEquiv.toAlgHom.restrictScalars ℚ
  have he : M = e D := h.spectral_theorem
  have hd : aeval D g = diagonal (fun i =>
      (((1-h.eigenvalues i) / h.eigenvalues i : ℝ):ℂ)) := by
    simp only [D,diagonal_eval,hg]
  exact (congrArg (fun T : Square d => aeval T g) he).trans
    ((aeval_algHom_apply e D g).trans (congrArg e hd))

theorem onRange_kernel (f : Fin 4 → ℚ[X]) (i : Fin 4)
    (v : Fin d → ℂ) (hv : A *ᵥ v = 0) :
    aeval (Aᴴ*A) (onRange f i) *ᵥ v = 0 := by
  rw [onRange,map_mul,aeval_X,← mulVec_mulVec,← mulVec_mulVec,hv,mulVec_zero,mulVec_zero]

end BoundaryDomains.Factor
