import Statement.Bounds.ResourceOrder.ScaleExamples
import Paper.Bounds.ResourceOrder.AffineResource

/-! # Both exponents in III 10.2 occur with the same cost function -/

noncomputable section
namespace BoundaryDomains.Bounds.Experiment

variable {α z : ℝ}

theorem price_scale (ha : 0 < α) (hz : 0 < z) (hz' : z ≤ 1) :
    0 < scalePrice α z ∧
    z ^ (-α) ≤ Real.log (scalePrice α z : ℝ) ∧
    Real.log (scalePrice α z : ℝ) ≤ 2*z ^ (-α) := by
  have hone : 1 ≤ z ^ (-α) := by
    simpa using Real.rpow_le_rpow_of_nonpos hz hz' (neg_nonpos.mpr ha.le)
  have hh : Real.exp (z ^ (-α)) ≤ (scalePrice α z : ℝ) := Nat.le_ceil _
  have hp := (Real.exp_pos _).trans_le hh
  refine ⟨by exact_mod_cast hp, (Real.le_log_iff_exp_le hp).mpr hh, ?_⟩
  apply (Real.log_le_iff_le_exp hp).mpr
  refine (Nat.ceil_lt_add_one (Real.exp_pos _).le).le.trans ?_
  rw [two_mul,Real.exp_add]
  have hx := Real.add_one_le_exp (z ^ (-α))
  nlinarith

theorem price_minimum (ha : 0 < α) (hz : 0 < z) (hz' : z ≤ 1)
    (e : ℝ → ℝ) {w : ℝ} (he : e z ≤ w)
    (hinv : ∀ u, 0 < u → u ≤ 1 → e u ≤ w → u ≤ z) :
    (priced α e).actual w 1 = ((scalePrice α z : ℝ) : EReal) := by
  refine le_antisymm ((priced α e).actual_le_cost (x := ⟨z,hz,hz'⟩) he le_rfl) ?_
  refine le_iInf fun u => le_iInf fun hu => le_iInf fun _ => ?_
  apply EReal.coe_le_coe_iff.mpr
  change (scalePrice α z : ℝ) ≤ scalePrice α u.val
  apply Nat.cast_le.mpr
  exact Nat.ceil_mono (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_nonpos
    u.property.1 (hinv _ u.property.1 u.property.2 hu) (neg_nonpos.mpr ha.le)))

/-- Both choices use the identity conversion in each direction. A linear
forward estimate and a square-root reverse estimate permit different rates. -/
theorem sharp_scales (ha : 0 < α) :
    let Y := priced α id
    let X := priced α Real.sqrt
    (∀ u, 0 < Y.cost u ∧ X.cost u = Y.cost u ∧ X.score u = Y.score u ∧
      Y.error u ≤ X.error u ∧ X.error u ≤ Real.sqrt (Y.error u) ∧
      Y.error u ≤ Real.sqrt (Y.error u)) ∧
    ∀ z : ℝ, 0 < z → z ≤ 1 →
      Y.actual z 1 = ((scalePrice α z : ℝ) : EReal) ∧
      X.actual z 1 = ((scalePrice α (z^2) : ℝ) : EReal) ∧
      z ^ (-α) ≤ Real.log (scalePrice α z : ℝ) ∧
      Real.log (scalePrice α z : ℝ) ≤ 2*z ^ (-α) ∧
      z ^ (-(2*α)) ≤ Real.log (scalePrice α (z^2) : ℝ) ∧
      Real.log (scalePrice α (z^2) : ℝ) ≤ 2*z ^ (-(2*α)) := by
  constructor
  · intro u
    have hu := u.property
    have hl : u.val ≤ Real.sqrt u.val :=
      (Real.le_sqrt hu.1.le hu.1.le).mpr (by nlinarith [hu.1,hu.2])
    have hp := (price_scale ha hu.1 hu.2).1
    exact ⟨Nat.cast_pos.mpr hp,rfl,rfl,hl,le_rfl,hl⟩
  · intro z hz hz'
    have hz₂ : z^2 ≤ 1 := by nlinarith
    have hp₂ : 0 < z^2 := sq_pos_of_pos hz
    have hpow : (z^2) ^ (-α) = z ^ (-(2*α)) := by
      rw [← Real.rpow_natCast_mul hz.le]
      norm_num
    refine ⟨price_minimum ha hz hz' id le_rfl (fun _ _ _ h => h),
      price_minimum ha hp₂ hz₂ Real.sqrt (Real.sqrt_sq hz.le).le ?_,
      (price_scale ha hz hz').2.1,(price_scale ha hz hz').2.2,?_⟩
    · intro u hu _ h
      nlinarith [Real.sq_sqrt hu.le,Real.sqrt_nonneg u]
    · rw [← hpow]
      exact (price_scale ha hp₂ hz₂).2

end BoundaryDomains.Bounds.Experiment
