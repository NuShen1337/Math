import Theoretical.Inverse.IntegerLevels.HeightRange
import Theoretical.Inverse.Interpolation.RampBound

/-! # A repeated level lies beyond the last discontinuity -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

variable {i j : ℕ}

theorem stall_depth (hi : 0 < i) (hu : i ≤ d)
    (he : height d ((i+1)/2) = height d i) : d.factorization 2 ≤ height d i := by
  by_contra! hn
  have hh := (height_bounds (parent_position hi).1 ((parent_position hi).2.1.trans hu)).2
  rw [he] at hh
  obtain ⟨a,ha⟩ := (Nat.prime_two.pow_dvd_iff_le_factorization (hi.trans_le hu).ne').mpr
    (show height d i+1 ≤ d.factorization 2 from hn)
  have hi' : i ≤ 2*a := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(height d i) by positivity)
    rw [← mul_assoc,← pow_succ,← ha]
    exact (height_bounds hi hu).1
  exact hh.not_ge ((Nat.mul_le_mul_left _ (show (i+1)/2 ≤ a by omega)).trans_eq ha.symm)

theorem fraction_mem (hi : 0 < i) (hu : i ≤ d) :
    fraction d i (height d i) ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨hl,hh⟩ := height_bounds hi hu
  have hd : 0 < (d:ℝ) := by exact_mod_cast hi.trans_le hu
  have h₁ : (2:ℝ)^(height d i)*i ≤ d := by exact_mod_cast hl
  have h₂ : (d:ℝ) < 2^(height d i+1)*(i:ℝ) := by exact_mod_cast hh
  rw [pow_succ] at h₂
  unfold fraction
  constructor <;> field_simp <;> linarith

theorem position_mem (hi : 0 < i) (hu : i ≤ d) :
    position d i ∈ Set.Icc (0:ℝ) 1 := by
  have hh := fraction_mem hi hu
  have hk := ramp_range (d.factorization 2) (height d i)
  exact ⟨mul_nonneg hk.1 hh.1,(mul_le_of_le_one_left hh.1 hk.2).trans hh.2⟩

end BoundaryDomains.Clock.Curve
