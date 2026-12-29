import Theoretical.Bounds.OrientedExamples.ScalarCount

/-! # The two incoming leaf contributions preclude three simultaneous low directions -/

noncomputable section
namespace BoundaryDomains.Bounds.Oriented

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical
variable {H : Square 1} {D : Table (Fin 3) 1} {z : ℝ}

theorem inward_bound {x : ℝ} (hx : x ∈ readings inward 1 (1/2)) : x ≤ 2 := by
  obtain ⟨D,hd,h,rfl⟩ := hx
  have hc : (∑ i, lowCount (h i) (1/2)) ≤ 2 := by
    rw [Fin.sum_univ_three]
    simp only [scalar_count]
    have ht : ¬ ((incoming inward D 0 0 0).re ≤ 1/2 ∧
        (incoming inward D 1 0 0).re ≤ 1/2 ∧ (incoming inward D 2 0 0).re ≤ 1/2) := by
      norm_num [incoming,inward]
      have he := scalar_le_one (hd 0).2
      intros
      linarith
    split_ifs <;> first | decide | exact (ht ⟨by assumption,by assumption,by assumption⟩).elim
  simpa using (Nat.cast_le (α:=ℝ)).mpr hc

theorem outward_bound {x : ℝ} (hx : x ∈ readings outward 1 (1/2)) : x ≤ 3 := by
  obtain ⟨D,_,h,rfl⟩ := hx
  simpa using (Nat.cast_le (α:=ℝ)).mpr (finite_three (z:=1/2) outward h)

end BoundaryDomains.Bounds.Oriented
