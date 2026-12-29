import Statement.Foundations.Quantifiers.MetricLoss
import Theoretical.Foundations.GroupActions.Stationary

/-! # The normalization constant and the arithmetic-geometric mean bound -/

noncomputable section
namespace BoundaryDomains.Forms

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
open RankCost

variable {d : ℕ} {G : Type} [Group G]
variable {X : Type} [Group X] {i j : X →* G} {c : X → X →* G}
variable {ρ σ τ : G →* Sq d} {A B C : Sq d}

theorem midpointLoss_eq (ha : A.PosDef) (hb : B.PosDef) :
    midpointLoss A B = pairLoss A B - d * Real.log 2 := by
  have hd := ((isUnit_iff_isUnit_det _).mp (ha.add hb).isUnit).ne_zero
  have h : ‖(1/2 : ℂ)‖ = (2 : ℝ)⁻¹ := by simp [one_div]
  unfold midpointLoss pairLoss logDet
  rw [det_smul,Fintype.card_fin,norm_mul,norm_pow,h,
    Real.log_mul (by positivity) (norm_ne_zero_iff.mpr hd),Real.log_pow,Real.log_inv]
  ring

theorem metricLoss_eq (ha : A.PosDef) (hb : B.PosDef) (hc : C.PosDef) :
    metricLoss A B C = totalLoss A B C - 3*d*Real.log 2 := by
  rw [metricLoss,midpointLoss_eq ha hb,midpointLoss_eq hb hc,
    midpointLoss_eq hc ha,totalLoss]
  ring

theorem log_arithmetic_mean {x : ℝ} (hx : 0 < x) :
    Real.log 2 + Real.log x / 2 ≤ Real.log (1+x) := by
  have hm : 2^2*x ≤ (1+x)^2 := by nlinarith [sq_nonneg (x-1)]
  have hh := Real.log_le_log (by positivity) hm
  rw [Real.log_mul (by positivity) hx.ne',Real.log_pow,Real.log_pow] at hh
  norm_num at hh
  linarith

theorem pairLoss_identity_lower (hb : B.PosDef) :
    d * Real.log 2 ≤ pairLoss 1 B := by
  let U := hb.1.eigenvectorUnitary
  have hr : B = resolve U hb.1.eigenvalues := hb.1.spectral_theorem
  have h := sum_le_sum (s := univ) (fun k _ => log_arithmetic_mean (hb.eigenvalues_pos k))
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← sum_div] at h
  rw [pairLoss,logDet_one,hr,← resolve_one U,resolve_add,
    resolve_logDet U (fun k => by linarith [hb.eigenvalues_pos k]),
    resolve_logDet U hb.eigenvalues_pos]
  linarith

theorem midpointLoss_nonneg (ha : A.PosDef) (hb : B.PosDef) :
    0 ≤ midpointLoss A B := by
  obtain ⟨J,hJ,he⟩ := congruence_normalizer ha
  rw [midpointLoss_eq ha hb,← pairLoss_congr hJ ha hb,he]
  exact sub_nonneg.mpr (pairLoss_identity_lower
    (hb.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hJ)))

theorem metricLoss_nonneg (ha : A.PosDef) (hb : B.PosDef) (hc : C.PosDef) :
    0 ≤ metricLoss A B C := by
  exact add_nonneg (add_nonneg (midpointLoss_nonneg ha hb) (midpointLoss_nonneg hb hc))
    (midpointLoss_nonneg hc ha)

end BoundaryDomains.Forms
