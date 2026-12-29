import Statement.Bounds.Geometry.DistanceData
import Theoretical.Bounds.Weights.Ports

/-! # Exact distance changes under orthogonal color coordinates -/

noncomputable section
namespace BoundaryDomains.Bounds

open Matrix
open scoped Matrix

variable {m d k : ℕ} {ε Φ t : ℝ}

theorem withColor_pair (x y : Block ℝ m 1) (i j : Fin k) (he : 0 ≤ ε) :
    pair (withColor x i ε) (withColor y j ε) =
      pair x y + if i = j then ε/4 else 0 := by
  simp only [pair, trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
    Fin.sum_univ_one, withColor, Matrix.of_apply, Matrix.col_apply,
    Fin.sum_univ_add, Fin.append_left, Fin.append_right, star_trivial,
    RCLike.re_to_real]
  simp [ite_mul, ← sq, div_pow, Real.sq_sqrt he, eq_comm]

theorem withColor_energy (x y : Block ℝ m 1) (i j : Fin k) (he : 0 ≤ ε) :
    energy (withColor x i ε - withColor y j ε) =
      energy (x-y) + if i = j then 0 else ε/2 := by
  rw [energy_diff,energy_diff]
  simp only [energy,withColor_pair x x i i he,withColor_pair y y j j he,withColor_pair x y i j he]
  split_ifs <;> ring

theorem pair_radius {x y : Block ℝ d 1} (hx : energy x ≤ Φ^2) (hy : energy y ≤ Φ^2) :
    |pair x y| ≤ Φ^2 := by
  have h₁ := energy_nonneg (x-y)
  rw [energy_diff] at h₁
  have h₂ := energy_nonneg (x + (1:ℝ) • y)
  rw [energy_expand] at h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem radial_distance {x y : Block ℝ d 1} {a b : Block ℝ m 1}
    (hp : 0 < Φ) (hx : energy x ≤ Φ^2) (hy : energy y ≤ Φ^2)
    (ha : energy a = energy x) (hb : energy b = energy y)
    (hl : 1 - ε/(4*Φ^2) ≤ t) (hu : t ≤ 1) (ht : pair a b = t * pair x y) :
    |energy (a-b) - energy (x-y)| ≤ ε/2 := by
  rw [energy_diff,energy_diff,ha,hb,ht]
  have h : 0 ≤ 1-t := by linarith
  rw [show energy x + energy y - 2 * (t * pair x y) -
    (energy x + energy y - 2 * pair x y) = (2*(1-t)) * pair x y by ring,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*(1-t))]
  refine (mul_le_mul_of_nonneg_left (pair_radius hx hy) (by positivity : 0 ≤ 2*(1-t))).trans ?_
  have hh := (le_div_iff₀ (by positivity : 0 < 4*Φ^2)).mp
    (show 1-t ≤ ε/(4*Φ^2) from by linarith)
  linarith

theorem corrected_squared {x y : ℝ} (hx : 1 ≤ x) (he : 0 ≤ ε)
    (h : |y-x| ≤ ε/2) : x ≤ y+ε/2 ∧ y+ε/2 ≤ (1+ε)^2*x := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  refine ⟨by linarith,?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hx he,
    mul_nonneg (sq_nonneg ε) (by linarith : 0 ≤ x)]

end BoundaryDomains.Bounds
