import Statement.Inverse.Neutral.TrajectoryData
import Theoretical.Inverse.Clocks.Clock
import Theoretical.Inverse.Clocks.ClockScalar

/-! # The rational update stays inside the positive unit interval -/

noncomputable section
namespace BoundaryDomains.Clock

open Matrix Finset Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n p q N : ℕ} {F : Coeff} {t : ℝ} {A B C D : Square d}

theorem step_bounds (hp : 0 < p) : 0 < stepRat p ∧ stepRat p ≤ 1/32 := by
  unfold stepRat
  constructor
  · positivity
  · exact one_div_le_one_div_of_le (by norm_num) (by have : (1:ℚ) ≤ p := by exact_mod_cast hp
                                                     linarith)

theorem read_bounds (hp : 0 < p) (hq : q ≤ p) {r h : ℚ}
    (hr : 0 < r) (hr' : r ≤ 1) (hh : 0 ≤ h) (hh' : h ≤ 1) :
    (1-stepRat p)*r^q ≤ readRat p q r h ∧ readRat p q r h ≤ r^q ∧
      0 < dropRat p r ∧ dropRat p r < readRat p q r h := by
  obtain ⟨hb,hb'⟩ := step_bounds hp
  have hl := pow_le_pow_of_le_one hr.le hr' hq
  have hu := pow_le_pow_of_le_one hr.le hr' (show q ≤ 2*p by omega)
  have hv : r^(2*p)*h ≤ r^q := (mul_le_of_le_one_right (by positivity) hh').trans hu
  have hw : (1-stepRat p)*r^q ≤ readRat p q r h :=
    le_add_of_nonneg_right (by positivity)
  refine ⟨hw,?_,by unfold dropRat; positivity,lt_of_lt_of_le ?_ hw⟩
  · unfold readRat
    linarith [mul_le_mul_of_nonneg_left hv hb.le]
  · unfold dropRat
    exact (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2*stepRat p)).trans_lt
      (mul_lt_mul_of_pos_right (by linarith) (by positivity))

end BoundaryDomains.Clock
