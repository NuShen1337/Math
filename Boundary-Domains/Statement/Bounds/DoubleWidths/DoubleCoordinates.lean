import Statement.Bounds.Spectra.SpectralData

/-! # Doubling the columns of each block without changing the vertex set -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix RealBlocks
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
  {n : ℕ} {t a : ℝ} {H B L : Square n} {r : V → ℕ} {e : (Σ v, Fin (r v)) ≃ Fin n}

def doubleLabels (e : (Σ v, Fin (r v)) ≃ Fin n) :
    (Σ v, Fin (r v+r v)) ≃ Fin (n+n) :=
  (Equiv.sigmaCongrRight (fun v => (finSumFinEquiv (m := r v) (n := r v)).symm)).trans
    ((Equiv.sigmaSumDistrib _ _).trans ((Equiv.sumCongr e e).trans finSumFinEquiv))

def regular (a : ℝ) (A : Square n) : Square n :=
  (1+a)⁻¹ • (A + a • (1 : Square n))

end BoundaryDomains.Bounds.Spectral
