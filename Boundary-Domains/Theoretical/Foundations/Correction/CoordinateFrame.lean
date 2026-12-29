import Statement.Foundations.Correction.CoordinateLines
import Theoretical.Foundations.Tables.Compactness
import Theoretical.Foundations.Coefficients.EntryAlgebra

/-! # Column, projection and partial isometry for a coordinate line -/

noncomputable section
namespace BoundaryDomains.Correction

open Matrix Finset Reader
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {k d n s : ℕ} {I : Type} {F : Coeff} {z : ℝ}

theorem col_field (F : Coeff) (i : Fin d) : Entries F (unitCol i) := by
  intro a b
  rw [unitCol,Matrix.single_apply]
  split
  · exact F.one
  · exact F.zero

theorem col_iso (i : Fin d) : (unitCol i)ᴴ * unitCol i = 1 := by
  rw [unitCol,conjTranspose_single,star_one,single_mul_single_same,one_mul]
  ext a b
  rw [Subsingleton.elim a 0,Subsingleton.elim b 0]
  simp

theorem col_line (i : Fin d) : unitCol i * (unitCol i)ᴴ = line i := by
  simp [unitCol,line,conjTranspose_single,single_mul_single_same]

theorem line_field (F : Coeff) (i : Fin d) : Entries F (line i) :=
  col_line i ▸ (col_field F i).mul (col_field F i).star

theorem line_proj (i : Fin d) : IsProjection (line i) := by
  constructor <;> simp [line,conjTranspose_single,single_mul_single_same]

theorem line_rank (i : Fin d) : (line i).rank = 1 := by
  have he := (line_proj i).trace_eq_rank
  rw [line,Matrix.trace_single_eq_same,eq_comm] at he
  exact_mod_cast he

theorem line_orth {i j : Fin d} (h : i ≠ j) : line i * line j = 0 := by
  exact Matrix.single_mul_single_of_ne _ _ _ _ h _

theorem shift_axis (i j : Fin d) :
    AxisMap (line i) (line j) (Matrix.single j i 1) ∧
    unitCol j = Matrix.single j i (1:ℂ) * unitCol i := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩ <;> simp [line,unitCol,conjTranspose_single,single_mul_single_same]

end BoundaryDomains.Correction
