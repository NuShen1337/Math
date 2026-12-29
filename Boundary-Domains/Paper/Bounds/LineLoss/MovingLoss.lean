import Paper.Bounds.LineLoss.BoolLoss

/-! # A fixed rank cost as the trace loss tends to zero -/

noncomputable section
namespace BoundaryDomains.Bounds.Loss

open Matrix Finset Plateau
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical
variable {x t : ℝ}

theorem line_losses (hx : 0 < x) (hu : x < 1) :
    Fits .complex lineEdge x (linePair x) ∧
      ‖linePair x false * linePair x true‖ = x ∧
      sample lineEdge (linePair x) = ((1,1/2),x^2/2) := by
  have hh := line_norm ⟨hx.le,hu.le⟩
  refine ⟨⟨fun i => (line_units ⟨hx.le,hu.le⟩ i).1,fun _ _ _ => by simp [Coeff.admits],
    ?_⟩,hh,?_⟩
  · rintro _ _ ⟨rfl,rfl⟩
    exact hh.le
  rw [sample,line_score ⟨hx.le,hu.le⟩,line_price hx hu.le,line_soft]

theorem free_alternative :
    Fits .complex lineEdge 0 (linePair 0) ∧ sample lineEdge (linePair 0) = ((1,0),0) := by
  refine ⟨⟨fun i => (line_units ⟨le_rfl,zero_le_one⟩ i).1,fun _ _ _ => by simp [Coeff.admits],
    ?_⟩,?_⟩
  · rintro _ _ ⟨rfl,rfl⟩
    exact (line_norm ⟨le_rfl,zero_le_one⟩).le
  rw [sample,line_score ⟨le_rfl,zero_le_one⟩,line_free,line_soft]
  norm_num

theorem no_reverse_constant (C : ℝ) :
    ∃ P : Table Bool 2, (∀ i, IsProjection (P i)) ∧ score P = 1 ∧
      C * traceError lineEdge P < price lineEdge P := by
  let x := 1/(|C|+2)
  have hx : 0 < x := by unfold x; positivity
  have hu : x < 1 := (div_lt_one (by positivity : 0 < |C|+2)).mpr (by linarith [abs_nonneg C])
  refine ⟨linePair x,fun i => (line_units ⟨hx.le,hu.le⟩ i).1,line_score ⟨hx.le,hu.le⟩,?_⟩
  rw [line_soft,line_price hx hu.le]
  unfold x
  field_simp
  nlinarith [le_abs_self C,abs_nonneg C,sq_nonneg |C|]

end BoundaryDomains.Bounds.Loss
