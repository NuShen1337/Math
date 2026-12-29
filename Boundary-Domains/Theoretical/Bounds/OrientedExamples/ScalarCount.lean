import Statement.Bounds.OrientedExamples.DirectedStar
import Theoretical.Bounds.OrientedCut.TransferCut

/-! # Counting low eigenvalues in order one -/

noncomputable section
namespace BoundaryDomains.Bounds.Oriented

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical
variable {H : Square 1} {D : Table (Fin 3) 1} {z : ℝ}

theorem reverse_star (i j : Fin 3) : i ∈ outward j ↔ j ∈ inward i := by
  fin_cases i <;> fin_cases j <;> simp [outward,inward]

theorem scalar_count (h : H.PosSemidef) (z : ℝ) :
    lowCount h z = if (H 0 0).re ≤ z then 1 else 0 := by
  have he : (H 0 0).re = h.isHermitian.eigenvalues 0 := by
    have hs := h.isHermitian.trace_eq_sum_eigenvalues
    simp [trace,Matrix.diag_apply] at hs
    rw [hs]
    rfl
  rw [lowCount,he]
  by_cases ha : h.isHermitian.eigenvalues 0 ≤ z <;>
    simp [Finset.univ_unique,Finset.filter_singleton,ha]

theorem scalar_le_one (h : H ≤ 1) : (H 0 0).re ≤ 1 := by
  have hn : 0 ≤ (1-H) 0 0 := (sub_nonneg.mpr h).posSemidef.diag_nonneg
  rw [Matrix.sub_apply,Matrix.one_apply_eq,sub_nonneg] at hn
  exact hn.1

theorem finite_three (R : Fin 3 → Finset (Fin 3))
    (h : ∀ i, (incoming R D i).PosSemidef) :
    (∑ i, lowCount (h i) z) ≤ 3 := by
  have hh (i) : lowCount (h i) z ≤ 1 := by rw [scalar_count]; split <;> decide
  simpa using sum_le_sum (s:=univ) fun i _ => hh i

end BoundaryDomains.Bounds.Oriented
