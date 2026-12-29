import Statement.Bounds.Bridge.ReserveData

/-! # Signed means recover the inner product with the original dimension unchanged -/

noncomputable section
namespace BoundaryDomains.Bounds.Bridge

open Module Finset Anchor Worst
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {p n m d s Δ χ q r : ℕ} {M δ ε : V → V → ℝ}
variable {G : Test V s Δ} {Φ h : ℝ}

theorem centers_inner (X Y : Label p → Space m) (i j : Bool) :
    ⟪center X i,center Y j⟫_ℝ =
      (∑ a : Fin p, ∑ b : Fin p, ⟪X (i,a),Y (j,b)⟫_ℝ) / (p:ℝ)^2 := by
  unfold center
  rw [real_inner_smul_left,real_inner_smul_right,sum_inner]
  simp only [inner_sum,div_eq_mul_inv]
  ring

theorem split_mean (X Y : Label p → Space m) (i j : Bool) :
    meanDist X Y i j =
      (∑ a : Fin p, ∑ _ : Fin p, ‖X (i,a)‖^2) / (p:ℝ)^2 +
      (∑ _ : Fin p, ∑ b : Fin p, ‖Y (j,b)‖^2) / (p:ℝ)^2 -
      2 * ⟪center X i,center Y j⟫_ℝ := by
  unfold meanDist
  simp only [centers_inner,norm_sub_sq_real,sum_sub_distrib,sum_add_distrib,← mul_sum]
  ring

theorem signed_mean (hh : 0 < h) (X Y : Label p → Space m) :
    2 * h * ⟪decoded h X,decoded h Y⟫_ℝ =
      meanDist X Y false true + meanDist X Y true false -
      meanDist X Y false false - meanDist X Y true true := by
  have hs := Real.sqrt_pos.mpr hh
  unfold decoded
  rw [real_inner_smul_left,real_inner_smul_right]
  simp only [inner_sub_left,inner_sub_right,split_mean]
  field_simp
  rw [Real.sq_sqrt hh.le]
  ring

end BoundaryDomains.Bounds.Bridge
