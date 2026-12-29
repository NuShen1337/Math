import Statement.Bounds.Spectra.MaskData
import Paper.Bounds.Spectra.PairShift

/-! # Coordinate projections and the edge mask -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix Unitary Reduction Factor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Classical ENat

variable {V : Type} {E : V → V → Prop} {F : Coeff}
  {n k m d D : ℕ} {t w x τ : ℝ} {H B : Square n}
  {r : V → ℕ} {e : (Σ v, Fin (r v)) ≃ Fin n}

theorem cell_projection (e : (Σ v, Fin (r v)) ≃ Fin n) (v : V) : IsProjection (cell e v) :=
  (frame_projection (insert_iso e v)).1

theorem cell_mul (e : (Σ v, Fin (r v)) ≃ Fin n) (v : V) :
    cell e v * insertBlock e v = insertBlock e v := by
  rw [cell,Matrix.mul_assoc,insert_iso,Matrix.mul_one]

theorem cell_miss (e : (Σ v, Fin (r v)) ≃ Fin n) {v u : V} (h : v ≠ u) :
    cell e v * insertBlock e u = 0 := by
  have he := restrict_both e v u 1
  rw [Matrix.mul_one,restrict_off e h] at he
  rw [cell,Matrix.mul_assoc,he,Matrix.mul_zero]

theorem edge_norm (e : (Σ v, Fin (r v)) ≃ Fin n) (v u : V) (H : Square n) :
    ‖cell e v * H * cell e u‖ ≤ ‖block ℂ e v u H‖ := by
  have he : cell e v * H * cell e u =
      insertBlock e v * block ℂ e v u H * (insertBlock e u)ᴴ := by
    rw [← restrict_both]
    simp only [cell,Matrix.mul_assoc]
  rw [he]
  refine (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (by rw [l2_opNorm_conjTranspose];exact frame_contraction (insert_iso e u))).trans ?_)
  exact (l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
    (frame_contraction (insert_iso e v)))

variable [Fintype V]

theorem cell_sum (e : (Σ v, Fin (r v)) ≃ Fin n) :
    ∑ v, cell e v = 1 := by
  have h (u : V) : (∑ v, cell e v) * insertBlock e u =
      (1 : Square n) * insertBlock e u := by
    rw [Matrix.sum_mul,Finset.sum_eq_single u,cell_mul,Matrix.one_mul]
    · intro v _ h
      exact cell_miss e h
    · simp
  ext i j
  obtain ⟨⟨u,k⟩,rfl⟩ := e.surjective j
  have he := h u
  rw [restrict_cols,restrict_cols] at he
  exact congrFun (congrFun he i) k

theorem masked_at (E : V → V → Prop) (e : (Σ v, Fin (r v)) ≃ Fin n)
    (v u : V) (H : Square n) :
    block ℂ e v u (masked E e H) = if E v u then block ℂ e v u H else 0 := by
  have he (a b : V) : block ℂ e v u (cell e a * H * cell e b) =
      (cell e a * insertBlock e v)ᴴ * H * (cell e b * insertBlock e u) := by
    rw [← restrict_both,conjTranspose_mul,(cell_projection e a).hermitian]
    simp only [Matrix.mul_assoc]
  rw [masked,map_sum,Finset.sum_eq_single v,map_sum,Finset.sum_eq_single u]
  · split
    · rw [he,cell_mul,cell_mul,restrict_both]
    · rw [map_zero]
  · intro b _ hb
    split
    · rw [he,cell_miss e hb,Matrix.mul_zero]
    · rw [map_zero]
  · simp
  · intro a _ ha
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro b _
    split
    · rw [he,cell_miss e ha,conjTranspose_zero,Matrix.zero_mul,Matrix.zero_mul]
    · rw [map_zero]
  · simp

end BoundaryDomains.Bounds.Spectral
