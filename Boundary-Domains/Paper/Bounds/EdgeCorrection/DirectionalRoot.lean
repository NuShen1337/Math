import Theoretical.Bounds.EdgeCorrection.EdgeRoot
import Paper.Bounds.Spectra.GramCells

/-! # The row-root sum is positive, block-diagonal, and bounded by the degree -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix Finset Unitary Reduction Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {n d k m : ℕ} {X Y Z A H P Q : Square n} {w t : ℝ}
variable {V : Type} {E : V → V → Prop} {r : V → ℕ}
  {e : (Σ v, Fin (r v)) ≃ Fin n} {Δ : ℕ}

theorem cells_disjoint {u v : V} (hu : u ≠ v) : cell e u * cell e v = 0 := by
  change cell e u * (insertBlock e v * (insertBlock e v)ᴴ) = 0
  rw [← Matrix.mul_assoc,cell_miss e hu,Matrix.zero_mul]

theorem row_sides (e : (Σ v, Fin (r v)) ≃ Fin n) (H : Square n) (u v : V) :
    let R := rowRoot (cell e u * H * cell e v)
    cell e u * R = R ∧ R * cell e u = R := by
  exact root_support (cell_projection e u)
    (by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,(cell_projection e u).idem])

theorem directed_zero (e : (Σ v, Fin (r v)) ≃ Fin n) (H : Square n) {u v : V}
    (hu : u ≠ v) : (cell e u * H * cell e v).trace = 0 := by
  rw [trace_mul_cycle,cells_disjoint hu.symm,Matrix.zero_mul,trace_zero]

variable [Fintype V]

theorem roots_commute (E : V → V → Prop) (e : (Σ v, Fin (r v)) ≃ Fin n)
    (H : Square n) (i : V) : cell e i * rootSum E e H = rootSum E e H * cell e i := by
  unfold rootSum
  simp only [Matrix.mul_sum,Matrix.sum_mul]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  split
  · obtain ⟨ha,hb⟩ := row_sides e H u v
    by_cases hi : i = u
    · subst u
      exact ha.trans hb.symm
    have hl : cell e i * rowRoot (cell e u * H * cell e v) = 0 := by
      nth_rw 1 [← ha]
      rw [← Matrix.mul_assoc,cells_disjoint hi,Matrix.zero_mul]
    have hr : rowRoot (cell e u * H * cell e v) * cell e i = 0 := by
      nth_rw 1 [← hb]
      rw [Matrix.mul_assoc,cells_disjoint (Ne.symm hi),Matrix.mul_zero]
    rw [hl,hr]
  · rw [Matrix.mul_zero,Matrix.zero_mul]

theorem roots_positive (E : V → V → Prop) (e : (Σ v, Fin (r v)) ≃ Fin n)
    (H : Square n) : 0 ≤ rootSum E e H := by
  exact sum_nonneg fun u _ => sum_nonneg fun v _ => by
    split
    · exact root_nonnegative _
    · exact le_rfl

theorem roots_le (e : (Σ v, Fin (r v)) ≃ Fin n) (hd : ∀ u, degree E u ≤ Δ)
    (hw : 0 ≤ w) (h : ∀ u v, E u v → ‖block ℂ e u v H‖ ≤ w) :
    rootSum E e H ≤ ((Δ:ℝ)*w) • (1 : Square n) := by
  rw [← cell_sum e,Finset.smul_sum]
  refine sum_le_sum fun u _ => ?_
  apply le_trans (b:=∑ v, if E u v then w • cell e u else 0)
  · refine sum_le_sum fun v _ => ?_
    split
    · next he =>
      exact root_order (cell_projection e u)
        (by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,(cell_projection e u).idem])
        ((edge_norm e u v H).trans (h u v he))
    · exact le_rfl
  rw [← Finset.sum_filter,Finset.sum_const,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  exact smul_le_smul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (hd u)) hw) (cell_projection e u).positive.nonneg

end BoundaryDomains.Bounds.Spectral
