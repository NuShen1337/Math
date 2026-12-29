import Theoretical.Bounds.OrientedExamples.ScalarCount

/-! # Extremal scalar contractions for the outward and inward tests -/

noncomputable section
namespace BoundaryDomains.Bounds.Oriented

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical
variable {H : Square 1} {D : Table (Fin 3) 1} {z : ℝ}

theorem outward_witness : (3:ℝ) ∈ readings outward 1 (1/2) := by
  let D : Table (Fin 3) 1 := fun i => if i = 0 then ((1:ℝ)/2) • 1 else 1
  have hd (i) : 0 ≤ D i ∧ D i ≤ 1 := by
    unfold D
    split
    · exact ⟨smul_nonneg (by norm_num) zero_le_one,
        smul_le_of_le_one_left zero_le_one (by norm_num)⟩
    · exact ⟨zero_le_one,le_rfl⟩
  let h := incoming_pos outward hd
  have he (i) : lowCount (h i) (1/2) = 1 := by
    rw [scalar_count]
    fin_cases i <;> norm_num [incoming,outward,D,Matrix.smul_apply]
  refine ⟨D,hd,h,?_⟩
  simp only [he]
  simp

theorem inward_witness : (2:ℝ) ∈ readings inward 1 (1/2) := by
  let D : Table (Fin 3) 1 := fun _ => 1
  have hd (i) : 0 ≤ D i ∧ D i ≤ 1 := ⟨zero_le_one,le_rfl⟩
  let h := incoming_pos inward hd
  refine ⟨D,hd,h,?_⟩
  rw [Fin.sum_univ_three]
  norm_num [scalar_count,incoming,inward,D,Matrix.ofNat_apply]

end BoundaryDomains.Bounds.Oriented
