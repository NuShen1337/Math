import Paper.Bounds.EdgeCorrection.DirectionalRoot
import Theoretical.Bounds.EdgeCorrection.EdgeNorm
import Paper.Bounds.Arithmetic.MaskBound

/-! # Positivity and the maximum-degree estimate for the summed correction -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix Finset Unitary Reduction Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {n d k m : ℕ} {X Y Z A H P Q : Square n} {w t : ℝ}
variable {V : Type} [Fintype V] {E : V → V → Prop} {r : V → ℕ}
  {e : (Σ v, Fin (r v)) ≃ Fin n} {Δ : ℕ}

theorem block_positive (e : (Σ v, Fin (r v)) ≃ Fin n)
    (hs : ∀ u v, E u v → E v u) (hh : H.IsHermitian) :
    0 ≤ blockAddition E e H := by
  rw [blockAddition,sub_nonneg]
  apply pair_sum
  intro u v
  by_cases he : E u v
  · simp only [he,hs _ _ he,ite_true]
    have hp := addition_positive (cell e u * H * cell e v)
    rw [edgeAddition,sub_nonneg,conjTranspose_mul,conjTranspose_mul,
      (cell_projection e u).hermitian,(cell_projection e v).hermitian,hh.eq,
      ← Matrix.mul_assoc] at hp
    exact hp
  · have he' : ¬ E v u := fun h => he (hs _ _ h)
    simp [he,he']

theorem block_norm_bound (e : (Σ v, Fin (r v)) ≃ Fin n)
    (hs : ∀ u v, E u v → E v u) (hd : ∀ u, degree E u ≤ Δ)
    (hh : H.IsHermitian) (hw : 0 ≤ w) (h : ∀ u v, E u v → ‖block ℂ e u v H‖ ≤ w) :
    ‖blockAddition E e H‖ ≤ 2*(Δ:ℝ)*w := by
  obtain ⟨_,hn⟩ := mask_shift e hs hd hh hw h
  exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg
    (sub_le_sub (roots_le e hd hw h) (le_refl (masked E e H))) (block_positive e hs hh)).trans hn

end BoundaryDomains.Bounds.Spectral
