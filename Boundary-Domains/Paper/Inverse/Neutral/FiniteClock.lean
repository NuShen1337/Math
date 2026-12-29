import Theoretical.Inverse.Neutral.ClockLower
import Paper.Inverse.Realization.ClockCrossing
import Theoretical.Inverse.RationalPath.UpperSteps

/-! # The clock in finite order and the logarithmic lower bound -/

noncomputable section
namespace BoundaryDomains.Clock

open Matrix Finset Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n p q N : ℕ} {F : Coeff} {t : ℝ} {A B C D : Square d}

open Real

theorem no_exact (hd : 0 < d) (hq : 0 < q) (hp : q < p) (F : Coeff) :
    0 < price F (neutral p q) d 0 := by
  refine lt_of_le_of_ne (price_nonneg _ _ _ _) fun h => ?_
  obtain ⟨X,hX,hh⟩ := (no_charge _ le_rfl hd).mp h.symm
  obtain ⟨hr,hr'⟩ := positive_defect (hX 0).1
  obtain ⟨hs,hs'⟩ := positive_defect (hX 1).1
  have hn := residual_bound hX hh
  rw [mul_zero,norm_le_zero_iff] at hn
  exact clock_obstruction hd hq hp hr hr' hs hs' _ hn

theorem clock_lower (hq : 0 < q) (hp : q < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (F : Coeff) (d : ℕ), 0 < d →
      price F (neutral p q) d t = 0 → c*t^(-exponent p q) ≤ log d := by
  have hb : 0 < stepSize p := (clock_constants hq hp.le).1
  have hc := (scale_bounds hq hp).2.1
  let γ := (p:ℝ)/q
  let α := exponent p q
  let K := (stepSize p)^α * log 2 / (scale p q * 4^γ + stepSize p)
  have hk : 0 < K := by
    have hl : 0 < log 2 := log_pos (by norm_num)
    unfold K
    positivity
  refine ⟨K*2^(-α),by positivity,?_⟩
  have hτ : 0 < stepSize p * (1/4:ℝ)^γ / 2 := by positivity
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hτ)] with t ht ht'
  change 0 < t at ht
  change t < _ at ht'
  intro F d hd he
  obtain ⟨X,hX,h⟩ := (no_charge _ ht.le hd).mp he
  obtain ⟨hr,hr'⟩ := positive_defect (hX 0).1
  obtain ⟨hs,hs'⟩ := positive_defect (hX 1).1
  have hv := (spectral_crossing hd hq hp hr hr' hs hs' _
    (mul_pos (by norm_num : (0:ℝ)<2) ht) (by change 2*t ≤ stepSize p * (1/4:ℝ)^γ; linarith)
    (residual_bound hX h)).2
  rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) ht.le,← mul_assoc] at hv
  exact hv

end BoundaryDomains.Clock
