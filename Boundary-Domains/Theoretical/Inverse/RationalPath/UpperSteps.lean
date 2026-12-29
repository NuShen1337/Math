import Theoretical.Inverse.RationalPath.PathBounds
import Theoretical.Inverse.Clocks.ClockScale

/-! # A sufficient number of steps for a prescribed error -/

noncomputable section
namespace BoundaryDomains.Clock

open Matrix Finset Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n p q N : ℕ} {F : Coeff} {t : ℝ} {A B C D : Square d}

open Real

theorem exponent_bounds (hq : 0 < q) (hp : q < p) :
    0 < exponent p q ∧ exponent p q < 1 ∧
      ((p:ℝ)/q)*(-exponent p q) = 1-(p:ℝ)/q := by
  have hg := (scale_bounds hq hp).1
  have hh : 0 < (p:ℝ)/q := by linarith
  unfold exponent
  refine ⟨sub_pos.mpr (inv_lt_one_of_one_lt₀ hg),sub_lt_self _ (by positivity),?_⟩
  rw [mul_neg,mul_sub,mul_one,mul_inv_cancel₀ hh.ne']
  ring

theorem error_step (a : Trajectory p q) (hq : 0 < q) (hp : q < p)
    (ht : 0 < t) (hN : t^(-exponent p q) ≤ (N:ℝ)*(((p:ℝ)/q - 1)*stepSize p)) :
    a.error N ≤ t := by
  obtain ⟨hg,_,hc⟩ := scale_bounds hq hp
  obtain ⟨ha,_,he⟩ := exponent_bounds hq hp
  have hb : 0 < stepSize p := (clock_constants hq hp.le).1
  have hv (i : ℕ) : 0 < (a.ρ i : ℝ) := by exact_mod_cast a.positive i
  have hm := power_progress (fun i => (a.ρ i:ℝ)) hg hb (by simp [a.start]) hv
    (fun i => (a.decrease hq hp.le i).2.1) N
  have hu := hv N
  refine (a.decrease hq hp.le N).2.2.trans ((mul_le_of_le_one_left (by positivity)
    (hc.trans (by norm_num : (1:ℝ)/4 ≤ 1))).trans ?_)
  by_contra! hn
  have ht' := Real.rpow_lt_rpow_of_neg ht hn (neg_neg_of_pos ha)
  rw [← Real.rpow_mul hu.le,he] at ht'
  linarith

end BoundaryDomains.Clock
