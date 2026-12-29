import Statement.Inverse.Interpolation.RateCurve
import Theoretical.Inverse.Advance.StepRatio

/-! # Increments of the reciprocal power of the site -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem m_positive : 0 < L.m := by
  exact inv_pos.mpr (sub_pos.mpr L.delta_lt)

theorem m_gt : 1 < L.m := by
  exact (one_lt_inv₀ (sub_pos.mpr L.delta_lt)).mpr (sub_lt_self _ L.delta_pos)

theorem order_successor (j : ℕ) : L.orderAt (j+1) < L.orderAt j := by
  have h : 0 < L.gapFactor (L.orderAt j) := Real.rpow_pos_of_pos (L.order_mem j).1 _
  exact sub_pos.mp ((mul_pos (mul_pos (mul_pos (by norm_num) L.c_pos)
    L.gamma_pos) h).trans_le (L.step_loss j))

theorem increment (j : ℕ) :
    ∃ x ∈ Set.Ioo (L.orderAt (j+1)) (L.orderAt j),
      (L.amplitude (j+1)-L.amplitude j)*L.gapFactor x =
        (1-L.δ)*(L.orderAt j-L.orderAt (j+1)) := by
  have hrl := (L.order_mem (j+1)).1
  have hi := L.order_successor j
  have hcont : ContinuousOn (fun x : ℝ => x^(L.δ-1))
      (Set.Icc (L.orderAt (j+1)) (L.orderAt j)) :=
    fun x hx => (Real.hasDerivAt_rpow_const (Or.inl (hrl.trans_le hx.1).ne')).continuousAt.continuousWithinAt
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope _ (fun x => (L.δ-1)*x^(L.δ-1-1))
    hi hcont (fun x h => Real.hasDerivAt_rpow_const (Or.inl (hrl.trans h.1).ne'))
  have hp := hrl.trans hx.1
  rw [show L.δ-1-1 = -(2-L.δ) by ring,Real.rpow_neg hp.le,← div_eq_mul_inv] at he
  have he' := (div_eq_div_iff (Real.rpow_pos_of_pos hp _).ne' (sub_pos.mpr hi).ne').mp he
  refine ⟨x,hx,?_⟩
  unfold amplitude gapFactor
  linarith only [he']

theorem increment_factor (hs : 0 < s) (hx : s/2 ≤ x) :
    L.gapFactor s/4 ≤ L.gapFactor x := by
  have he := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (sub_le_self (2:ℝ) L.delta_pos.le)
  rw [Real.rpow_two] at he
  refine le_trans ?_ (L.factor_mono (by positivity) hx)
  unfold gapFactor
  rw [Real.div_rpow hs.le (by norm_num)]
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg hs.le _) (by positivity) (by linarith)

end BoundaryDomains.Clock.Curve
