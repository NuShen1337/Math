import Theoretical.Bounds.EdgeCorrection.DirectedDiagonal
import Paper.Bounds.EdgeCorrection.DirectionalRoot

/-! # The block equations survive the diagonal congruence -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix Finset Reduction Factor Unitary
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {n d k m : ℕ} {X Y Z A H P Q : Square n} {w t : ℝ}
variable {V : Type} {E : V → V → Prop} {r : V → ℕ}
  {e : (Σ v, Fin (r v)) ≃ Fin n} {Δ : ℕ}

theorem cell_compress (e : (Σ v, Fin (r v)) ≃ Fin n) (u v : V) (X : Square n) :
    cell e u * X * cell e v = insertBlock e u * block ℂ e u v X * (insertBlock e v)ᴴ := by
  rw [← restrict_both]
  simp only [cell,Matrix.mul_assoc]

theorem block_compress (e : (Σ v, Fin (r v)) ≃ Fin n) (u v : V) (X : Square n) :
    block ℂ e u v (cell e u * X * cell e v) = block ℂ e u v X := by
  rw [cell_compress,← restrict_both,← Matrix.mul_assoc,← Matrix.mul_assoc,insert_iso,
    Matrix.one_mul,Matrix.mul_assoc,insert_iso,Matrix.mul_one]

theorem block_normalize {u v : V} (hx : 0 ≤ X)
    (hu : cell e u * X = X * cell e u) (hv : cell e v * X = X * cell e v)
    (hb : block ℂ e u v Y = block ℂ e u v Z) :
    block ℂ e u v (normalizer X * Y * normalizer X) =
      block ℂ e u v (normalizer X * Z * normalizer X) := by
  have h (B : Square n) : cell e u * (normalizer X * B * normalizer X) * cell e v =
      normalizer X * (cell e u * B * cell e v) * normalizer X := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,normalize_commute hx hu,
      Matrix.mul_assoc _ (normalizer X) (cell e v),← normalize_commute hx hv]
    simp only [Matrix.mul_assoc]
  rw [← block_compress,← block_compress _ _ _ (normalizer X * Z * normalizer X),
    h,h,cell_compress e u v Y,cell_compress e u v Z,hb]

theorem block_offdiag {u v : V} (hne : u ≠ v) (hu : cell e u * X = X * cell e u) :
    block ℂ e u v X = 0 := by
  rw [← block_compress,hu,Matrix.mul_assoc,cells_disjoint hne,Matrix.mul_zero,map_zero]

end BoundaryDomains.Bounds.Spectral
