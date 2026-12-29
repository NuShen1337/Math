import Theoretical.Bounds.EdgeCorrection.EdgeRoot
import Theoretical.Bounds.MetricCuts.DiagonalOrder

/-! # The sum of singular values as the trace of a Gram square root -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix Finset Forms Unitary
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {n d k m : ℕ} {X Y Z A H P Q : Square n} {w t : ℝ}

theorem sqrt_spectral (h : H.PosSemidef) :
    CFC.sqrt H = resolve h.isHermitian.eigenvectorUnitary
      (fun i => Real.sqrt (h.isHermitian.eigenvalues i)) := by
  let U := h.isHermitian.eigenvectorUnitary
  let f := fun i => Real.sqrt (h.isHermitian.eigenvalues i)
  have hn : 0 ≤ resolve U f := by
    have h₀ : resolve U (fun _ => 0) = 0 := by rw [resolve_const];simp
    rw [← h₀,Flow.resolved_le]
    exact fun i => Real.sqrt_nonneg _
  apply (CFC.sqrt_eq_iff _ _ h.nonneg hn).mpr
  have he : (fun i => f i*f i) = h.isHermitian.eigenvalues :=
    funext fun i => Real.mul_self_sqrt (h.eigenvalues_nonneg i)
  rw [resolve_mul,he]
  exact h.isHermitian.spectral_theorem.symm

theorem singular_trace (B : Block ℂ m k) :
    (rowRoot Bᴴ).trace.re = ∑ i, singularList B i := by
  rw [rowRoot,conjTranspose_conjTranspose,
    sqrt_spectral (posSemidef_conjTranspose_mul_self _),resolve_trace]
  rfl

end BoundaryDomains.Bounds.Spectral
