import Statement.Bounds.Spectra.SpectralData

/-! # Polynomial matrix conditions at a fixed spectrum cut -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix Finset Reduction Factor Unitary
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {n d k m : ℕ} {X Y Z A H P Q : Square n} {w t : ℝ}
variable {V : Type} {E : V → V → Prop} {r : V → ℕ}
  {e : (Σ v, Fin (r v)) ≃ Fin n} {Δ : ℕ}

/-- The permutation allows the diagonalization to be listed in either order.
It identifies the first m places with the eigenvalues strictly above the cut. -/
def DiagonalTest (E : V → V → Prop) (e : (Σ v, Fin (r v)) ≃ Fin n) (X : Square n)
    (t : ℝ) (m : ℕ) : Prop :=
  (∀ u, block ℂ e u u (Xᴴ*X) = 1) ∧
  (∀ u v, E u v → block ℂ e u v (Xᴴ*X) = 0) ∧ m ≤ n ∧
  ∃ (U : Square n) (s : Fin n → ℝ) (σ : Equiv.Perm (Fin n)),
    Uᴴ*U = 1 ∧ Xᴴ*X = U * diagonal (fun i => (s i : ℂ)) * Uᴴ ∧
    (∀ i, 0 ≤ s i) ∧ (∀ i, i.val < m ↔ t < s (σ i))

end BoundaryDomains.Bounds.Spectral
