import Statement.Bounds.Spectra.SpectralData
import Theoretical.Bounds.ExactTests.TestBlocks
import Theoretical.Foundations.Corners.CornerRead
import Theoretical.Foundations.Coefficients.FieldArithmetic

/-! # Orthogonal coordinates for blocks of unequal and possibly zero sizes -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix Unitary Reduction Factor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Classical ENat

variable {V : Type} {E : V → V → Prop} {F : Coeff}
  {n k m d D : ℕ} {t w x τ : ℝ} {H B : Square n}
  {r : V → ℕ} {e : (Σ v, Fin (r v)) ≃ Fin n}

theorem insert_field (F : Coeff) (e : (Σ v, Fin (r v)) ≃ Fin n) (v : V)
    (i : Fin n) (j : Fin (r v)) : F.admits (insertBlock e v i j) := by
  simp only [insertBlock,submatrix_apply,id_eq,Matrix.one_apply]
  split <;> [exact F.one; exact F.zero]

theorem restrict_cols (e : (Σ v, Fin (r v)) ≃ Fin n) (v : V) (Y : Block ℂ d n) :
    Y * insertBlock e v = splitColumns e Y v := by
  ext i j
  simp [insertBlock,splitColumns,Matrix.mul_apply,Matrix.one_apply]

theorem restrict_both (e : (Σ v, Fin (r v)) ≃ Fin n) (v u : V) (H : Square n) :
    (insertBlock e v)ᴴ * H * insertBlock e u = block ℂ e v u H := by
  ext i j
  rw [restrict_cols]
  change _ = H (e ⟨v,i⟩) (e ⟨u,j⟩)
  simp [insertBlock,splitColumns,Matrix.mul_apply,Matrix.one_apply]

theorem restrict_one (e : (Σ v, Fin (r v)) ≃ Fin n) (v : V) :
    block ℂ e v v 1 = 1 := by
  ext i j
  change (1 : Square n) (e ⟨v,i⟩) (e ⟨v,j⟩) = _
  simp [Matrix.one_apply]

theorem restrict_off (e : (Σ v, Fin (r v)) ≃ Fin n) {v u : V} (h : v ≠ u) :
    block ℂ e v u 1 = 0 := by
  ext i j
  change (1 : Square n) (e ⟨v,i⟩) (e ⟨u,j⟩) = 0
  simp [h]

theorem insert_iso (e : (Σ v, Fin (r v)) ≃ Fin n) (v : V) :
    (insertBlock e v)ᴴ * insertBlock e v = 1 := by
  simpa only [Matrix.mul_one,restrict_one] using restrict_both e v v 1

theorem block_norm (e : (Σ v, Fin (r v)) ≃ Fin n) (v u : V) (H : Square n) :
    ‖block ℂ e v u H‖ ≤ ‖H‖ := by
  rw [← restrict_both]
  refine (l2_opNorm_mul _ _).trans ?_
  apply (mul_le_of_le_one_right (norm_nonneg _) (frame_contraction (insert_iso e u))).trans
  refine (l2_opNorm_mul _ _).trans ?_
  rw [l2_opNorm_conjTranspose]
  exact mul_le_of_le_one_left (norm_nonneg _) (frame_contraction (insert_iso e v))

theorem trace_size (g : Gram F E) : g.mat.trace = g.size := by
  have he (i : Fin g.size) : g.mat i i = 1 := by
    obtain ⟨⟨v,j⟩,rfl⟩ := g.labels.surjective i
    have hi := congrFun (congrFun (g.identity v) j) j
    rw [Matrix.one_apply_eq] at hi
    exact hi
  rw [Matrix.trace]
  simp [Matrix.diag_apply,he]

theorem size_sum [Fintype V] (e : (Σ v, Fin (r v)) ≃ Fin n) :
    ∑ v, r v = n := by
  simpa using Fintype.card_congr e

theorem make_labels [Fintype V] (r : V → ℕ) :
    Nonempty ((Σ v, Fin (r v)) ≃ Fin (∑ v, r v)) :=
  ⟨Fintype.equivOfCardEq (by simp)⟩

end BoundaryDomains.Bounds.Spectral
