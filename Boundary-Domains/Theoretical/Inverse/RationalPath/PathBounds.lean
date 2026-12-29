import Theoretical.Inverse.RationalPath.ScalarPath
import Theoretical.Inverse.Orders.Rate

/-! # Bounds for the size of a single rational step -/

noncomputable section
namespace BoundaryDomains.Clock

open Matrix Finset Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n p q N : ℕ} {F : Coeff} {t : ℝ} {A B C D : Square d}

theorem Trajectory.decrease (a : Trajectory p q) (hq : 0 < q) (hp : q ≤ p) (j : ℕ) :
    0 < a.error j ∧ stepSize p * (a.ρ j : ℝ)^((p:ℝ)/q) ≤ a.error j ∧
      a.error j ≤ scale p q * (a.ρ j : ℝ)^((p:ℝ)/q) := by
  obtain ⟨hr,hr',hh,hh'⟩ := a.site j
  obtain ⟨hl,hu,he,_⟩ := read_bounds (hq.trans_le hp) hp hr hr' hh hh'
  rw [← a.reading j] at hl hu
  have hs : (stepRat p : ℝ) = stepSize p := by simp [stepRat,stepSize]
  obtain ⟨hb,hb',_⟩ := clock_constants hq hp
  change 0 < stepSize p at hb
  change stepSize p ≤ 1/32 at hb'
  have hae : a.error j = (dropRat p (a.r j) : ℝ) := by
    rw [error,a.next]
    push_cast
    ring
  refine ⟨hae.symm ▸ (show (0:ℝ) < ↑(dropRat p (a.r j)) by exact_mod_cast he),?_⟩
  have hz : (1-stepSize p)*(a.r j : ℝ)^q ≤ a.ρ j := by
    rw [← hs]
    exact_mod_cast hl
  obtain ⟨h1,h2⟩ := power_ratio hq (by linarith : 0 < 1-stepSize p)
    (by exact_mod_cast hr.le : (0:ℝ) ≤ a.r j) hz (by exact_mod_cast hu) p
  rw [hae,dropRat,scale]
  push_cast
  rw [hs]
  have hx : 0 < (a.ρ j : ℝ) := by exact_mod_cast a.positive j
  have hy : 0 < (a.r j : ℝ) := by exact_mod_cast hr
  constructor
  · apply mul_le_mul _ h1 (by positivity) (by positivity)
    linarith
  · rw [mul_assoc (3*stepSize p)]
    exact mul_le_mul (by linarith) h2 (by positivity) (by positivity)

end BoundaryDomains.Clock
