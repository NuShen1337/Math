import Theoretical.Inverse.Potential.Cumulative
import Theoretical.Inverse.Potential.LeadFraction
import Theoretical.Inverse.Ancestors.TwoAncestors

/-! # The faster orbit never gains a full step -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem orbit_advance (j : ℕ) :
    L.levelAt j - L.lead j * L.stepAt j ≤ L.fast^[j] 1 := by
  induction j with
  | zero => simp [lead_zero,level_zero]
  | succ j ih =>
    rw [Function.iterate_succ_apply',L.lead_next]
    obtain ⟨hl,hu⟩ := L.lead_bounds j
    have ht : L.lead j ≤ 1 := by linarith
    have hi := L.chord_input j hl ht
    have hd := L.uniform_discrepancy j hi.1 (sub_le_self _
      (mul_nonneg hl (L.step_pos j).le))
    have hh := L.fast_mono hi (L.fast_iterate j) ih
    linarith only [hd,hh,L.chord j hl ht,L.charged_error j]

theorem accumulated_advance (j : ℕ) :
    L.levelAt j - (4/5:ℝ)*L.stepAt j ≤ L.fast^[j] 1 := by
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_right (L.lead_bounds j).2
    (L.step_pos j).le) _).trans (L.orbit_advance j)

end BoundaryDomains.Clock.Curve
